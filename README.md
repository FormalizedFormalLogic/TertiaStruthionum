# TertiaStruthionum

TertiaStruthionum is an AI-driven Lean 4 formalization project built on [Foundation](https://github.com/FormalizedFormalLogic/Foundation). It is intended as a counterpart to [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri), focusing on set theory and second-order arithmetic. Its detailed scope is still being decided.

## Structure

- `FirstOrder/SetTheory`: set theory in first-order logic.
- `Vorspiel`: supplementary definitions and theorems for Mathlib.

## Building

```sh
lake exe cache get
lake build
```

## Reviewing pull requests

See [Running the PR review worker](.github/review/README.md) for operator setup and usage.
