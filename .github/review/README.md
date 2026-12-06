# Running the PR review worker

Run this from a trusted TertiaStruthionum checkout on the operator's Linux or macOS machine. The worker reads PR metadata with GitHub CLI. TauCetiReview fetches the exact PR head, merge base and pinned Mathlib source for each review. You can leave your working tree on the same branch throughout.

## Set up the operator machine

Install Python 3.11+, Git, GitHub CLI, uv and the Codex CLI. Sign in with `gh auth login` using an account that can read this private repository and comment on its PRs. The worker uses that login or an exported `GH_TOKEN` for the private source fetch. Export `OPENAI_API_KEY` on this machine for Codex inference.

Install the tested TauCetiReview revision in a separate checkout. From the TertiaStruthionum repository root, run the following once.

```sh
git clone https://github.com/TauCetiProject/TauCetiReview ../TauCetiReview
git -C ../TauCetiReview checkout --detach 4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a
uv sync --project ../TauCetiReview --frozen --python 3.11
```

Activate the environment in each worker shell.

```sh
. ../TauCetiReview/.venv/bin/activate
```

Create the opt-in label once if the repository does not already have it. Apply it to each PR to be reviewed (replace 42 with its number).

```sh
gh label create review-ready --color 1D76DB --description "Queue this PR for operator review"
gh pr edit 42 --add-label review-ready
```

## Run a review

```sh
python .github/review/worker.py --status          # list PRs and the reason each is ready or skipped
python .github/review/worker.py --pr 42           # run the six rubrics and print the review
python .github/review/worker.py --pr 42 --post    # run and publish a review on this PR
python .github/review/worker.py --once --post     # process the current queue once
python .github/review/worker.py --loop --post     # poll every five minutes until interrupted
```

`--status` only reads metadata. A preview calls the OpenAI API and uses a temporary review store. Adding `--post` runs a publication round billed separately and posts the scoreboard and findings under the operator's GitHub identity.

A PR becomes eligible when it is open, is out of draft, has the configured label and has a successful `Lean Action CI / build` check for its current head. The worker supplies that full SHA to the reviewer. Each new eligible head gets a fresh review of correctness, reuse, generality, API design, placement and proof quality. Selection also applies to `--pr`. Remove the label to stop queuing future reviews.

Use one operator machine for this experiment. The worker reads TauCetiReview's publication ledger in `${XDG_STATE_HOME:-~/.local/state}/FormalizedFormalLogic/TertiaStruthionum/review` to skip heads it already published. Runs sharing this directory are serialized. An interrupted publication can resume on the next posting pass. In preview-only polling, completed previews are remembered until the process exits. Each pass retries failed PRs on the next poll. The upstream archive and shared worker coordination are disabled, and the six checks use an empty roadmap directory. Selection and polling settings live in `config.toml`.
