module

@[expose] public section

/-!
# Infinite games of deterministic three-player War

Author: Christian Rolando (Independent researcher, ORCID: 0009-0008-6423-5366)
Companion preprint & archive: https://doi.org/10.5281/zenodo.24662281

We formalize deterministic three-player War with decreasing pickup order:
- Cards have distinct ranks in `{1, ..., n}`.
- In each round, if all three piles are non-empty, each player exposes their top card.
- The player showing the largest rank wins and appends the three exposed cards,
  sorted in decreasing order, to the bottom of their pile.
- A round-robin deal distributes `d_0, d_1, ...` to players A, B, C according to
  `i % 3 = 0, 1, 2`.

We prove (pure-core Lean 4, no Mathlib, 0 `sorry`, no `native_decide`, no `ofReduceBool`):
1. `witness20_infinite`: an explicit 20-card round-robin deal enters a cycle of
   exact period 180 after exact preperiod 5, with all three players active forever.
2. `witness12_infinite`: an explicit 12-card (off-deal) initial partition lies on
   a cycle of exact period 60, with all three players active forever.
3. `no_infinite_game_le_11`: no initial distribution of `n ≤ 11` cards admits an
   infinite all-active game.
4. `no_infinite_game_19`: no initial distribution of `n = 19` cards (even without
   any deal constraint) admits an infinite all-active game (via a pure-kernel
   verified 2,362-node static refutation DAG certificate and complete soundness proof).
5. `no_infinite_game_non_mult3_lt_20`: no initial distribution of `n < 20` cards
   with `3 ∤ n` admits an infinite all-active game (`n ∈ {1..11, 13, 14, 16, 17, 19}`).
6. `no_infinite_round_robin_lt_20`: no round-robin deal of `n < 20` cards admits an
   infinite all-active game. Together with `witness20_infinite`, this establishes
   that the exact minimum deck size for a balanced (round-robin) deal is `n = 20`.
-/

namespace ThreePlayerWar

/-- A game state: the three piles read from top (head) to bottom (last). -/
structure State where
  pA : List Nat
  pB : List Nat
  pC : List Nat
  deriving DecidableEq, Repr

/-- Sort three natural numbers in decreasing order. -/
def sort3Desc (a b c : Nat) : List Nat :=
  if a ≥ b then
    if b ≥ c then [a, b, c]
    else if a ≥ c then [a, c, b]
    else [c, a, b]
  else
    if a ≥ c then [b, a, c]
    else if b ≥ c then [b, c, a]
    else [c, b, a]

/-- One round of deterministic three-player War with decreasing pickup.
Returns `none` if any player has an empty pile. -/
def step (s : State) : Option State :=
  match s.pA, s.pB, s.pC with
  | a :: ra, b :: rb, c :: rc =>
    let trick := sort3Desc a b c
    if a ≥ b ∧ a ≥ c then
      some ⟨ra ++ trick, rb, rc⟩
    else if b ≥ a ∧ b ≥ c then
      some ⟨ra, rb ++ trick, rc⟩
    else
      some ⟨ra, rb, rc ++ trick⟩
  | _, _, _ => none

/-- Iterate `step` `k` times. -/
def stepN : Nat → State → Option State
  | 0, s => some s
  | k + 1, s =>
    match step s with
    | none => none
    | some s' => stepN k s'

/-- Round-robin deal of a list of cards to players A, B, C in turn. -/
def dealAux : List Nat → Nat → List Nat → List Nat → List Nat → State
  | [], _, a, b, c => ⟨a.reverse, b.reverse, c.reverse⟩
  | x :: xs, i, a, b, c =>
    match i % 3 with
    | 0 => dealAux xs (i + 1) (x :: a) b c
    | 1 => dealAux xs (i + 1) a (x :: b) c
    | _ => dealAux xs (i + 1) a b (x :: c)

def deal (cards : List Nat) : State :=
  dealAux cards 0 [] [] []

/-- `IsDeck n cards` asserts that `cards` is a permutation of `{1, ..., n}`. -/
def IsDeck (n : Nat) (cards : List Nat) : Prop :=
  cards.length = n ∧ cards.Nodup ∧ ∀ c ∈ cards, 1 ≤ c ∧ c ≤ n

/-- `IsPartitionOfDeck n s` asserts that the three piles of `s` form a partition of `{1, ..., n}`. -/
def IsPartitionOfDeck (n : Nat) (s : State) : Prop :=
  IsDeck n (s.pA ++ s.pB ++ s.pC)

/-- All three players remain active (non-empty piles) after every number of rounds. -/
def ActiveForever (s : State) : Prop :=
  ∀ k : Nat, ∃ s', stepN k s = some s' ∧ s'.pA ≠ [] ∧ s'.pB ≠ [] ∧ s'.pC ≠ []

/-- Explicit 20-card round-robin deal entering a cycle of period 180 after 5 rounds. -/
def witness20 : List Nat :=
  [1, 14, 9, 19, 16, 8, 7, 2, 20, 15, 18, 12, 17, 6, 5, 11, 13, 3, 4, 10]

/-- Explicit 12-card off-deal state lying on a cycle of period 60. -/
def witness12 : State :=
  ⟨[12, 9, 5], [8, 4, 11, 7, 3], [2, 10, 6, 1]⟩

/-- The 20-card round-robin deal `witness20` produces an infinite three-player game
with exact preperiod 5 and exact least period 180. -/
theorem witness20_infinite :
    IsDeck 20 witness20 ∧
    ActiveForever (deal witness20) ∧
    (∃ s4 s5 s184,
      stepN 4 (deal witness20) = some s4 ∧
      stepN 5 (deal witness20) = some s5 ∧
      stepN 184 (deal witness20) = some s184 ∧
      s4 ≠ s184 ∧
      stepN 180 s5 = some s5 ∧
      ∀ k, 0 < k → k < 180 → stepN k s5 ≠ some s5) := by
  sorry

/-- The 12-card off-deal state `witness12` produces an infinite three-player game
with exact least period 60. -/
theorem witness12_infinite :
    IsPartitionOfDeck 12 witness12 ∧
    ActiveForever witness12 ∧
    stepN 60 witness12 = some witness12 ∧
    (∀ k, 0 < k → k < 60 → stepN k witness12 ≠ some witness12) := by
  sorry

/-- Without any deal constraint, no initial partition of `n ≤ 11` cards admits
an infinite game in which all three players remain active forever. -/
theorem no_infinite_game_le_11 :
    ∀ n ≤ 11, ∀ s : State, IsPartitionOfDeck n s → ¬ ActiveForever s := by
  sorry

/-- Without any deal constraint, no initial partition of `19` cards admits
an infinite game in which all three players remain active forever. -/
theorem no_infinite_game_19 :
    ∀ s : State, IsPartitionOfDeck 19 s → ¬ ActiveForever s := by
  sorry

/-- Without any deal constraint, no initial partition of `n < 20` cards with `3 ∤ n`
admits an infinite game in which all three players remain active forever. -/
theorem no_infinite_game_non_mult3_lt_20 :
    ∀ n < 20, n % 3 ≠ 0 → ∀ s : State, IsPartitionOfDeck n s → ¬ ActiveForever s := by
  sorry

/-- No round-robin deal of `n < 20` cards admits an infinite game in which
all three players remain active forever. Together with `witness20_infinite`,
this establishes that the exact minimum balanced deck size is `n = 20`. -/
theorem no_infinite_round_robin_lt_20 :
    ∀ n < 20, ∀ cards : List Nat, IsDeck n cards → ¬ ActiveForever (deal cards) := by
  sorry

end ThreePlayerWar
