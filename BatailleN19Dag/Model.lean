module

@[expose] public section

/-!
# Three-player deterministic War (decreasing pickup) — Core Model

Pure-core Lean 4 (no Mathlib, no `sorry`, no `native_decide`).
Defines the concrete 3-player War transition, permanent-maxima runs,
the relaxed reference-state graph `K19`, its 3 phases, and `B ↔ C` symmetry.
-/

namespace BatailleN19Dag

/-- Concrete state of 3-player War: three ordered piles of card ranks. -/
abbrev State := List Nat × List Nat × List Nat

/-- Sort three numbers in decreasing order. -/
def sortDesc3 (a b c : Nat) : List Nat :=
  if a ≥ b then
    if b ≥ c then [a, b, c]
    else if a ≥ c then [a, c, b]
    else [c, a, b]
  else
    if a ≥ c then [b, a, c]
    else if b ≥ c then [b, c, a]
    else [c, b, a]

/-- Winner of a round (0 = A, 1 = B, 2 = C) given top cards a, b, c. -/
def roundWinner (a b c : Nat) : Nat :=
  if b < a ∧ c < a then 0
  else if a < b ∧ c < b then 1
  else 2

/-- One concrete round of 3-player War with decreasing pickup. -/
def roundStep (s : State) : Option State :=
  match s with
  | (a :: pa, b :: pb, c :: pc) =>
    let w := roundWinner a b c
    let tr := sortDesc3 a b c
    if w == 0 then some (pa ++ tr, pb, pc)
    else if w == 1 then some (pa, pb ++ tr, pc)
    else some (pa, pb, pc ++ tr)
  | _ => none

/-- Swap players B and C in a concrete state. -/
def swapBCState (s : State) : State :=
  (s.1, s.2.2, s.2.1)

/-- Six-tuple `(sA, sB, sC, iA, iB, iC)` of pile sizes and 0-based positions of permanent maxima. -/
abbrev Vec6 := Nat × Nat × Nat × Nat × Nat × Nat

/-- Swap players B and C in a reduced vector. -/
def swapBC (v : Vec6) : Vec6 :=
  let (s0, s1, s2, i0, i1, i2) := v
  (s0, s2, s1, i0, i2, i1)

/-- One relaxed transition on `Vec6` for winner `w ∈ {0, 1, 2}`. -/
def relaxedStep (v : Vec6) (w : Nat) : Option Vec6 :=
  let (s0, s1, s2, i0, i1, i2) := v
  if (i0 == 0 && w != 0) || (i1 == 0 && w != 1) || (i2 == 0 && w != 2) then
    none
  else
    let ns0 := if w == 0 then s0 + 2 else s0 - 1
    let ns1 := if w == 1 then s1 + 2 else s1 - 1
    let ns2 := if w == 2 then s2 + 2 else s2 - 1
    if ns0 < 3 || ns1 < 3 || ns2 < 3 then
      none
    else
      let ni0 := if i0 == 0 then s0 - 1 else i0 - 1
      let ni1 := if i1 == 0 then s1 - 1 else i1 - 1
      let ni2 := if i2 == 0 then s2 - 1 else i2 - 1
      some (ns0, ns1, ns2, ni0, ni1, ni2)

/-- Three-round relaxed successors from `u` that land in `alive`. -/
def threeStepEdges (alive : List Vec6) (u : Vec6) : List Vec6 :=
  [0, 1, 2].flatMap fun w0 =>
    match relaxedStep u w0 with
    | none => []
    | some v1 =>
      [0, 1, 2].flatMap fun w1 =>
        match relaxedStep v1 w1 with
        | none => []
        | some v2 =>
          [0, 1, 2].flatMap fun w2 =>
            match relaxedStep v2 w2 with
            | none => []
            | some v3 => if alive.contains v3 then [v3] else []

/-- Compute one pruning iteration (delete sources and sinks). -/
def pruneOnce (alive : List Vec6) : List Vec6 :=
  let hasOut (u : Vec6) := !(threeStepEdges alive u).isEmpty
  let allTargets := alive.flatMap (threeStepEdges alive)
  let hasIn (v : Vec6) := allTargets.contains v
  alive.filter fun v => hasOut v && hasIn v

/-- Iterated source/sink pruning (bounded by list length). -/
def coreFromFuel : Nat → List Vec6 → List Vec6
  | 0, alive => alive
  | fuel + 1, alive =>
    let nxt := pruneOnce alive
    if nxt.length == alive.length then alive
    else coreFromFuel fuel nxt

def coreFrom (alive : List Vec6) : List Vec6 :=
  coreFromFuel alive.length alive

/-- Compute the three phase sets `(phases0, phases1, phases2)` of a core `alive`. -/
def phasesOf (alive : List Vec6) : List Vec6 × List Vec6 × List Vec6 :=
  let triples := alive.flatMap fun u =>
    [0, 1, 2].flatMap fun w0 =>
      match relaxedStep u w0 with
      | none => []
      | some v1 =>
        [0, 1, 2].flatMap fun w1 =>
          match relaxedStep v1 w1 with
          | none => []
          | some v2 =>
            [0, 1, 2].flatMap fun w2 =>
              match relaxedStep v2 w2 with
              | none => []
              | some v3 => if alive.contains v3 then [(u, v1, v2)] else []
  let dedup (xs : List Vec6) : List Vec6 :=
    xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
  (dedup (triples.map (·.1)), dedup (triples.map (·.2.1)), dedup (triples.map (·.2.2)))

/-- The 12 reference vertices of `K_19` for the alternating-deal class `(1, 0, 0)`. -/
def K19 : List Vec6 := [
  (4, 3, 12, 1, 0, 6),
  (4, 6, 9, 1, 0, 3),
  (4, 6, 9, 1, 3, 0),
  (4, 9, 6, 1, 0, 3),
  (4, 9, 6, 1, 3, 0),
  (4, 12, 3, 1, 6, 0),
  (7, 3, 9, 1, 0, 6),
  (7, 6, 6, 1, 0, 3),
  (7, 6, 6, 1, 3, 0),
  (7, 6, 6, 4, 0, 3),
  (7, 6, 6, 4, 3, 0),
  (7, 9, 3, 1, 6, 0)
]

def removePair (alive : List Vec6) (v : Vec6) : List Vec6 :=
  coreFrom (alive.filter fun x => x != v && x != swapBC v)

def K19_step0 : List Vec6 := K19
def K19_step1 : List Vec6 := removePair K19_step0 (4, 6, 9, 1, 3, 0)
def K19_step2 : List Vec6 := removePair K19_step1 (7, 6, 6, 4, 0, 3)
def K19_step3 : List Vec6 := removePair K19_step2 (4, 6, 9, 1, 0, 3)

theorem K19_is_fixpoint : pruneOnce K19 = K19 := by decide
theorem K19_step1_len : K19_step1.length = 6 := by decide
theorem K19_step2_len : K19_step2.length = 2 := by decide
theorem K19_step3_empty : K19_step3 = [] := by decide

/-- Helper: `sortDesc3` is symmetric in its last two arguments when all three are distinct. -/
theorem sortDesc3_swap_bc (a b c : Nat) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    sortDesc3 a c b = sortDesc3 a b c := by
  unfold sortDesc3
  by_cases h1 : a ≥ c <;> by_cases h2 : c ≥ b <;> by_cases h3 : a ≥ b <;>
    simp [h1, h2, h3] <;> omega

/-- `roundStep` commutes with `swapBCState` when the three top cards are distinct. -/
theorem roundStep_swapBC (a b c : Nat) (pa pb pc : List Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    roundStep (swapBCState (a :: pa, b :: pb, c :: pc)) =
      (roundStep (a :: pa, b :: pb, c :: pc)).map swapBCState := by
  simp only [swapBCState, roundStep, roundWinner, Option.map]
  have hsort := sortDesc3_swap_bc a b c hab hac hbc
  by_cases h1 : b < a ∧ c < a
  · simp [h1, hsort]
  · by_cases h2 : a < b ∧ c < b
    · have h2' : ¬ (c < a ∧ b < a) := by omega
      have h2'' : ¬ (a < c ∧ b < c) := by omega
      simp [h1, h2, h2', h2'', hsort]
    · have h3 : a < c ∧ b < c := by omega
      have h3' : ¬ (c < a ∧ b < a) := by omega
      simp [h1, h2, h3, h3', hsort]

end BatailleN19Dag
