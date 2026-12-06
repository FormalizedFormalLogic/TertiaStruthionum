"""Select open PRs for the local TauCetiReview operator."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import tomllib

with Path(__file__).with_name("config.toml").open("rb") as stream:
    CONFIG = tomllib.load(stream)
REPO = CONFIG["repository"]
STATE = Path(os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state") / REPO / "review"
FIELDS = "state,isDraft,labels,headRefOid,statusCheckRollup"


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True, timeout=120)


def reason(pr, published):
    if pr["state"] != "OPEN":
        return "closed"
    if pr["isDraft"]:
        return "draft"
    if CONFIG["label"] not in {label["name"] for label in pr["labels"]}:
        return f"missing {CONFIG['label']}"
    if pr["headRefOid"] == published:
        return "already published"
    builds = [c for c in pr["statusCheckRollup"] or []
              if c.get("workflowName") == CONFIG["workflow"] and c.get("name") == CONFIG["job"]]
    if not builds:
        return "waiting for Lean CI"
    for build in builds:
        if build["status"] != "COMPLETED":
            return f"Lean CI: {build['status']}"
        if build["conclusion"] != "SUCCESS":
            return f"Lean CI: {build['conclusion']}"
    return "ready"


def review(number, head, post):
    env = os.environ.copy()
    # The reviewer's private HTTPS fetch uses a scoped token, not Git's local helpers.
    if not (env.get("GH_TOKEN") or env.get("GITHUB_TOKEN")):
        env["GH_TOKEN"] = gh("auth", "token", "--hostname", "github.com").strip()
    if post:
        # The CLI retains interrupted publications under its temporary directory.
        # Replay an existing plan before paying for another round on the same PR.
        spool = STATE / "work"
        spool.mkdir(exist_ok=True)
        env["TMPDIR"] = str(spool)
        recovery = subprocess.run(
            ["tauceti-review", str(number), "--repo", REPO, "--recover-only",
             "--store", str(STATE), "--workdir", str(spool)], env=env)
        if recovery.returncode == 0:
            return
        if recovery.returncode != 84:  # Upstream's "no pending publication" status.
            recovery.check_returncode()
    with tempfile.TemporaryDirectory() as tmp:
        roadmap = Path(tmp) / "roadmap"
        roadmap.mkdir()
        cmd = ["tauceti-review", str(number), "--repo", REPO, "--expect-head", head,
               "--reviewer", "codex", "--auth", "api", "--mode", "manual",
               "--rubrics", ",".join(CONFIG["rubrics"]), "--roadmap-dir", str(roadmap),
               "--no-archive", "--no-coordinate"]
        # A preview must not change the operator's publication ledger.
        cmd += ["--store", str(STATE), "--post"] if post else ["--fresh"]
        subprocess.run(cmd, env=env, check=True)


def scan(args, previewed):
    if args.pr is None:
        numbers = gh("api", "--paginate", f"repos/{REPO}/pulls?state=open&per_page=100",
                     "--jq", ".[].number").splitlines()
    else:
        numbers = [args.pr]
    if not numbers:
        print("No open pull requests.", flush=True)
    failed = False
    for number in numbers:
        try:
            # Fetch each PR immediately before dispatch, even during long multi-PR scans.
            pr = json.loads(gh("pr", "view", str(number), "--repo", REPO, "--json", FIELDS))
            ledger = STATE / "ledger.json"
            records = json.loads(ledger.read_text())["prs"] if ledger.exists() else {}
            published = records.get(str(number), {}).get("published_head_sha")
            status = reason(pr, published)
            head = pr["headRefOid"]
            if status == "ready" and (number, head) in previewed:
                status = "already previewed"
            print(f"#{number} {head[:12]}  {status}", flush=True)
            if status == "ready" and not args.status:
                review(number, head, args.post)
                if args.loop and not args.post:
                    previewed.add((number, head))
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            print(f"#{number}: {error}", file=sys.stderr)
            failed = True
    return not failed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--once", action="store_true", help="review eligible PRs once (default)")
    modes.add_argument("--loop", action="store_true", help="poll for eligible PRs")
    modes.add_argument("--status", action="store_true", help="show eligibility without inference")
    parser.add_argument("--pr", type=int, help="limit selection to this PR")
    parser.add_argument("--post", action="store_true", help="publish the reviews on GitHub")
    args = parser.parse_args()
    if args.status and args.post:
        parser.error("--status and --post cannot be used together")
    STATE.mkdir(parents=True, exist_ok=True, mode=0o700)
    with (STATE / "worker.lock").open("a") as lock:
        if not args.status:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                parser.exit(1, "Another review worker is running.\n")
        previewed = set()
        while True:
            try:
                ok = scan(args, previewed)
            except (OSError, subprocess.SubprocessError) as error:
                print(error, file=sys.stderr)
                ok = False
            if not args.loop:
                return 0 if ok else 1
            time.sleep(CONFIG["poll_seconds"])


if __name__ == "__main__":
    sys.exit(main())
