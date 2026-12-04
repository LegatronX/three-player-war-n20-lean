# Three-Player War: Exact Minimum Balanced Deck Size `n = 20` (Pure-Core Lean 4)

Author: **Christian Rolando** (Independent researcher, ORCID: `0009-0008-6423-5366`)  
Companion preprint & archive (v4): <https://doi.org/10.5281/zenodo.24847724> (concept DOI: <https://doi.org/10.5281/zenodo.24662281>)

Self-contained, pure-kernel Lean 4 formalization (`leanprover/lean4:v4.35.0-rc2`, **no Mathlib**, **0 `sorry`**, **no `native_decide`**, **no `ofReduceBool`**) proving:

1. `ThreePlayerWar.witness20_infinite` — explicit 20-card round-robin deal entering a cycle of exact least period 180 after preperiod 5.
2. `ThreePlayerWar.witness12_infinite` — explicit 12-card off-deal cycle of exact least period 60.
3. `ThreePlayerWar.no_infinite_game_le_11` — no all-active infinite game for `n ≤ 11` (free distribution).
4. `ThreePlayerWar.no_infinite_game_19` — no all-active infinite game for `n = 19` (free distribution), proved by verifying a 2,362-node static refutation DAG certificate in pure kernel (`by decide`) together with a complete semantic soundness proof and analytic reduction.
5. `ThreePlayerWar.no_infinite_game_non_mult3_lt_20` — no all-active infinite game for any `n < 20` with `3 ∤ n` (free distribution).
6. `ThreePlayerWar.no_infinite_round_robin_lt_20` — no all-active infinite game from any round-robin deal of `n < 20` cards (including `n ∈ {12, 15, 18}` via the phase obstruction `n ≥ 24`), establishing **`N_min = 20`**.

## Build locally

```sh
lake build
```
