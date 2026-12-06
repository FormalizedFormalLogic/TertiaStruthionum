# Proposal for operator-run review of Lean pull requests

A maintainer marks a topic-sized PR with `review-ready`. Once its Lean build passes, a worker on the operator's machine asks TauCetiReview to examine the change and post findings on the PR. The author addresses or contests the findings there. A maintainer decides when to merge. A topic may include both a statement and its proof.

| Where | Responsibility |
| --- | --- |
| GitHub | Hosts the diff, the opt-in label, the existing [Lean Action CI](../workflows/lean_action_ci.yml) build and the review discussion. |
| Operator's machine | Runs one worker, polls GitHub, checks eligibility and invokes the pinned review engine. The operator supplies GitHub and model credentials here. |
| TauCetiReview | Resolves the PR head and merge base, fetches both, prepares a read-only source tree and patch, runs the selected rubrics and posts a scoreboard and findings. The operator can review another PR without switching branches or pulling its code. |

## Selecting a PR

The proposed `.github/review/worker.py` reads `config.toml` beside it from a trusted checkout. The configuration identifies this repository, the opt-in label, build workflow and job, polling interval, engine revision, provider and rubrics. The first deployment has one operator and one review in flight. The operator creates the label once and starts the worker when review capacity is available.

| Proposed invocation | Effect |
| --- | --- |
| `python .github/review/worker.py --status` | List open PRs with their head and selection reason, without inference or posting. |
| `python .github/review/worker.py --pr N` | Evaluate one PR using the usual eligibility rules and report why it ran or was skipped. |
| `python .github/review/worker.py --once` | Review the oldest eligible PR, then exit. |
| `python .github/review/worker.py --loop` | Repeat on the operator's machine, polling every 120 seconds while idle. |

1. Read open, non-draft PRs carrying `review-ready` and capture each PR's full head SHA. Check the latest applicable `pull_request` run of `lean_action_ci.yml` for that PR and source head. Its `build` job must have completed successfully. Use the PR association to match the source head when Actions tests a synthetic merge commit. A missing job, an earlier green run followed by a pending rerun, or a green push on another branch does not qualify.
2. Look for a completed TauCetiReview scoreboard posted by the configured operator for this repository, PR and head. An adverse verdict counts as a completed review too. Leave the findings with the author until a new commit arrives. Paginate PRs and comments so restarting the worker gives the same decision. If GitHub cannot supply the selection data, retry with backoff.
3. Immediately before invoking the engine, recheck eligibility and pass the selected SHA through `--expect-head`. Read the engine's head-bound outcome and confirm publication on GitHub. If the head moved, reconsider the new head after its build. After a provider or posting failure, back off and reconcile the existing scoreboard and the engine's local publication records before retrying. A partial thread or an unparseable verdict leaves the review incomplete.
4. Keep `review-ready` on the PR across fixes so another push triggers a review of the new head. Removing it or converting the PR to draft pauses future rounds. Only the current head's scoreboard informs the maintainer's merge decision.

## Running the review engine

The pilot uses the standalone CLI with explicit project arguments. The first five angles are `correctness` (faithfulness to the cited mathematics), `reuse` (existing results), `generality` (unnecessary hypotheses), `api-design` (the public Lean interface) and `proof-quality` (readability and robustness). For example, a correctness finding should point to the binder or assumption that changes what the cited theorem says. A reuse finding should name a declaration the reviewer actually found. The CLI prepares pinned Mathlib sources; if Foundation sources are unavailable in its workspace, report that limit before drawing conclusions about reuse.

The following is the intended engine call, independent of the proposed Python interface. Install the CLI and select its engine/rubrics checkout at the [same upstream revision](https://github.com/TauCetiProject/TauCetiReview/tree/4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a). Supply the PR number, selected SHA, pinned checkout path and an empty local roadmap directory. The PR description and cited sources carry the mathematical target in this pilot. Keep a dedicated local engine store across runs for publication recovery.

```sh
tauceti-review "$pr" \
  --repo FormalizedFormalLogic/TertiaStruthionum --expect-head "$head" \
  --repo-dir "$review_engine" --roadmap-dir "$empty_roadmap" \
  --reviewer codex --auth api \
  --rubrics correctness,reuse,generality,api-design,proof-quality \
  --no-coordinate --no-archive --post
```

The host needs `git`, an authenticated `gh` identity able to read the target and publish PR comments and review threads, and the Codex CLI with `OPENAI_API_KEY` for API mode. Confirm that the operator's key can use the selected model in a one-PR trial. An interactive operator can alternatively select `--auth subscription` with a logged-in Codex CLI. The worker and credentials stay on the trusted host. Treat PR files as material to review and load executable worker code and policy from the trusted checkout.

## Trying the pilot

1. After the planned public release, choose a real topic PR and run the engine command once with `--post` omitted. Check that the displayed repo, head, diff, rubrics and model match the intended review. The public deployment matches the [upstream project setup](https://github.com/TauCetiProject/TauCetiTools/blob/main/docs/project-setup.md#repositories). A private rollout would need separate validation. The pilot keeps archives and cross-worker coordination disabled in either case.
2. Implement the small selector and enable posting for one labelled PR. Verify that pending CI skips it, green CI produces one scoreboard for its head, and a second poll or worker restart leaves that scoreboard alone.
3. Push a fix. Verify that the previous verdict stays attached to its old head, a fresh successful build makes the new head eligible, and only that head receives the next review. Repeat with an interrupted publication to check recovery before leaving the loop running.

This experiment needs only the existing Lean CI and the operator-run review process. A shared FFL review service, Forgive integration and automatic merging are outside its scope.

Upstream references: [CLI behavior](https://github.com/TauCetiProject/TauCetiReview/blob/4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a/REVIEWING.md), [CLI arguments](https://github.com/TauCetiProject/TauCetiReview/blob/4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a/runner/cli.py), [review rubrics](https://github.com/TauCetiProject/TauCetiReview/blob/4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a/rubrics/README.md), and [AlphaCentauri's review process](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/main/docs/workflow.md#review-and-merge).
