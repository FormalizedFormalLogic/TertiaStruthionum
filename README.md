# TertiaStruthionum

TertiaStruthionum is an AI-driven Lean 4 formalization project built on [Foundation](https://github.com/FormalizedFormalLogic/Foundation). It is intended as a counterpart to [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri), focusing on set theory and second-order arithmetic. Its detailed scope is still being decided.

Humans decide what to formalize, one GitHub issue at a time; AI agents write, review and maintain the Lean code. The process is [`docs/workflow.md`](docs/workflow.md), the contract for agents is [`AGENTS.md`](AGENTS.md), and the code conventions are [`docs/conventions.md`](docs/conventions.md).

## Structure

The directories mirror Foundation's.

- `FirstOrder/SetTheory`: set theory in first-order logic.
- `Vorspiel`: supplementary definitions and theorems for Mathlib.

## Building

Mathlib comes from its own cache, and Foundation, AlphaCentauri and this library from the shared FormalizedFormalLogic build cache. A miss compiles what is missing and is not an error.

```sh
just cache           # the prebuilt artifacts of the dependencies and of this library
just build           # the above, then TertiaStruthionum
just axiom-audit     # the axiom allowlist
just no-sorry        # sorry-freeness
just mk-all          # regenerate TertiaStruthionum.lean
just import-graph    # the module import graph, as import_graph.{png,pdf,html}
```

## Open problems

The [list of open problems](https://formalizedformallogic.github.io/TertiaStruthionum/open-problems/open-problems.json) stated in TertiaStruthionum, each declared by `open_problem`, is published as a JSON file. [OpenProblem](https://github.com/FormalizedFormalLogic/open-problem) generates it from the environment on every push to `main`; run `just open-problems` to write it locally.

## Reviewing pull requests

See [Running the PR review worker](.github/review/README.md) for operator setup and usage.

## Related projects

- [Foundation](https://github.com/FormalizedFormalLogic/Foundation): the library this project builds on and feeds back into.
- [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri): the sibling project on first-order arithmetic, and a dependency.
- [Concatenation](https://github.com/FormalizedFormalLogic/Concatenation): the sibling project on the theory of concatenation, whose process and infrastructure this project takes over.

## License

[Apache-2.0](./LICENSE)
