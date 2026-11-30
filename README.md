# Deterministic Three-Player War Cycles (Lean 4)

A self-contained, pure-kernel Lean 4 (`v4.35.0-rc2`, **Lean core only**, zero Mathlib dependency) formalization of infinite games in deterministic three-player War with decreasing pickup order.

- **Author**: Christian Rolando (Independent researcher, ORCID [`0009-0008-6423-5366`](https://orcid.org/0009-0008-6423-5366))
- **Companion preprint & archive**: [DOI 10.5281/zenodo.24662281](https://doi.org/10.5281/zenodo.24662281)

## Formalized Results

1. **`ThreePlayerWar.witness20_infinite`**: The explicit 20-card round-robin deal
   `[1, 14, 9, 19, 16, 8, 7, 2, 20, 15, 18, 12, 17, 6, 5, 11, 13, 3, 4, 10]`
   enters a cycle of exact least period `180` after exact preperiod `5`, with all three players active forever (improving on Davis's 23-card witness to Spivey's Question 5).
2. **`ThreePlayerWar.witness12_infinite`**: The explicit 12-card off-deal partition
   `([12, 9, 5], [8, 4, 11, 7, 3], [2, 10, 6, 1])` lies on a cycle of exact least period `60`.
3. **`ThreePlayerWar.no_infinite_game_le_11`**: Without any deal constraint, no initial partition of `n ≤ 11` cards admits an infinite game in which all three players remain active forever (proving the permanent-maxima lemma, tail rigidity modulo 3, and finiteness/pigeonhole from scratch). Together with `witness12_infinite`, this certifies that the exact minimum without a deal constraint is **`n = 12`**.

## Verification

- **Toolchain**: `leanprover/lean4:v4.35.0-rc2` (zero external dependencies)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, no `native_decide` / `Lean.ofReduceBool`)

```bash
lake build Challenge Solution
```
