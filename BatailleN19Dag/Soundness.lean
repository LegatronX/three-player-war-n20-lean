module

public import BatailleN19Dag.Model
public import BatailleN19Dag.DagCert
public import BatailleN19Dag.CheckV0
public import BatailleN19Dag.CheckV1
public import BatailleN19Dag.CheckV2

@[expose] public section

/-!
# Soundness of the Static DAG Refutation Checker (Pure-Core Lean 4)

No Mathlib, no `sorry`, no `native_decide`, no `ofReduceBool`.
Proves that if `checkSlice` and `checkRoot` return `true` on a DAG certificate,
then no infinite all-active 3-player War trajectory staying in `phases` can start
from that vertex. Combining `CheckV0`, `CheckV1`, `CheckV2` with `B ↔ C` symmetry
yields `no_phaseRun_K19`: no all-active 19-card trajectory can stay in `K_19`.
-/

namespace BatailleN19Dag

-- ============================================================================
-- 1. Helper lemmas on lists, pigeonhole (bijections on Fin 19), and paths
-- ============================================================================

/-- `L` is injective on labels `< 19`. -/
def Inj19 (L : Nat → Nat) : Prop :=
  ∀ a b, a < 19 → b < 19 → L a = L b → a = b

/-- All edges `(a, b) ∈ edges` satisfy `L b < L a`. -/
def SatEdges (L : Nat → Nat) (edges : List (Nat × Nat)) : Prop :=
  ∀ a b, (a, b) ∈ edges → L b < L a

theorem mem_of_contains_eq_true [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (h : l.contains x = true) : x ∈ l :=
  List.mem_of_elem_eq_true h

theorem contains_of_mem [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (h : x ∈ l) : l.contains x = true :=
  List.elem_eq_true_of_mem h

/-- Soundness of explicit transitivity paths `checkPathAux`. -/
theorem checkPathAux_sound {L : Nat → Nat} {edges : List (Nat × Nat)}
    (hsat : SatEdges L edges) :
    ∀ (cur : Nat) (rest : List Nat) (dst : Nat),
      checkPathAux edges cur rest dst = true →
      (cur = dst ∨ L dst < L cur) := by
  intro cur rest dst h
  induction rest generalizing cur with
  | nil =>
    simp [checkPathAux] at h
    exact Or.inl h
  | cons nxt tl ih =>
    simp [checkPathAux] at h
    have h1 : L nxt < L cur := hsat cur nxt h.1
    cases ih nxt h.2 with
    | inl heq => subst heq; exact Or.inr h1
    | inr hlt => exact Or.inr (Nat.lt_trans hlt h1)

/-- If `checkPath edges src dst path = true` and `src ≠ dst` (or `path` has ≥ 2 elements),
    actually we know `L dst < L src` whenever `src ≠ dst`, and if `src = dst` with `path = [src]`
    it would give `cur = dst`. Wait: in our DAG `coreGt` is acyclic so `src ≠ dst` always holds!
    Even better: check `L dst < L src` directly when `path` has at least one edge! -/
theorem checkPath_sound_of_ne {L : Nat → Nat} {edges : List (Nat × Nat)}
    (hsat : SatEdges L edges) {src dst : Nat} {path : List Nat}
    (h : checkPath edges src dst path = true) (hne : src ≠ dst) :
    L dst < L src := by
  cases path with
  | nil => simp [checkPath] at h
  | cons x rest =>
    simp [checkPath] at h
    rcases h with ⟨rfl, haux⟩
    cases checkPathAux_sound hsat x rest dst haux with
    | inl heq => exact absurd heq hne
    | inr hlt => exact hlt

/-- Soundness of `checkPath` without needing `src ≠ dst` when `L` is strict (if `L dst < L src`
    or `src = dst` -> we only ever need `L dst < L src` when `src ≠ dst` or from `SatEdges`). -/
theorem checkPath_sound_or_eq {L : Nat → Nat} {edges : List (Nat × Nat)}
    (hsat : SatEdges L edges) {src dst : Nat} {path : List Nat}
    (h : checkPath edges src dst path = true) :
    src = dst ∨ L dst < L src := by
  cases path with
  | nil => simp [checkPath] at h
  | cons x rest =>
    simp [checkPath] at h
    rcases h with ⟨rfl, haux⟩
    exact checkPathAux_sound hsat x rest dst haux

/-- Removing one element from a list containing all `y ∈ s` decreases length. -/
theorem length_erase_of_mem [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    by_cases hxeq : hd == x
    · have : hd = x := eq_of_beq hxeq
      subst this
      simp [List.erase]
    · simp [List.erase, hxeq]
      cases h with
      | head => simp at hxeq
      | tail _ htl => exact ih htl

theorem mem_erase_of_ne [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (h : y ∈ l) (hne : y ≠ x) : y ∈ l.erase x := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    by_cases hxeq : hd == x
    · have hdx : hd = x := eq_of_beq hxeq
      subst hdx
      simp [List.erase]
      cases h with
      | head => exact absurd rfl hne
      | tail _ htl => exact htl
    · simp [List.erase, hxeq]
      cases h with
      | head => exact Or.inl rfl
      | tail _ htl => exact Or.inr (ih htl)

/-- Pigeonhole on `Nat` lists: if `l` contains all `0 .. n-1`, then `n ≤ l.length`. -/
theorem le_length_of_forall_lt_mem :
    ∀ (n : Nat) (l : List Nat), (∀ x, x < n → x ∈ l) → n ≤ l.length := by
  intro n
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ k ih =>
    intro l hmem
    have hk : k ∈ l := hmem k (Nat.lt_succ_self k)
    have hsub : ∀ x, x < k → x ∈ l.erase k := fun x hx =>
      mem_erase_of_ne (hmem x (Nat.lt_succ_of_lt hx)) (Nat.ne_of_lt hx)
    have hle := ih (l.erase k) hsub
    have hlen := length_erase_of_mem hk
    omega

/-- If `l.length = n` and `l` contains every `x < n`, then `l` has no duplicates and all elements are `< n`. -/
theorem nodup_and_lt_of_surj :
    ∀ (n : Nat) (l : List Nat),
      l.length = n → (∀ x, x < n → x ∈ l) →
      (∀ i j, (hi : i < l.length) → (hj : j < l.length) → l[i] = l[j] → i = j) ∧
      (∀ x ∈ l, x < n) := by
  intro n
  induction n with
  | zero =>
    intro l hlen _
    cases l with
    | nil => exact ⟨fun i _ hi => absurd hi (Nat.not_lt_zero i), fun _ hx => by cases hx⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hsurj
    -- First show `k` occurs uniquely and `l.erase k` satisfies IH
    have hk : k ∈ l := hsurj k (Nat.lt_succ_self k)
    have hlen' : (l.erase k).length = k := by
      have := length_erase_of_mem hk; omega
    have hsurj' : ∀ x, x < k → x ∈ l.erase k := fun x hx =>
      mem_erase_of_ne (hsurj x (Nat.lt_succ_of_lt hx)) (Nat.ne_of_lt hx)
    have ⟨hnodup', hlt'⟩ := ih (l.erase k) hlen' hsurj'
    -- Every element of `l` is `< k + 1`
    have hlt : ∀ x ∈ l, x < k + 1 := by
      intro x hx
      by_cases hxk : x = k
      · omega
      · exact Nat.lt_succ_of_lt (hlt' x (mem_erase_of_ne hx hxk))
    -- No element can occur twice in `l`: if `l[i] = l[j]` with `i ≠ j`, removing `l[i]` at `i`
    -- leaves a list of length `k` still containing all `0..k`, contradicting `le_length_of_forall_lt_mem`!
    have hnodup : ∀ i j, (hi : i < l.length) → (hj : j < l.length) → l[i] = l[j] → i = j := by
      intro i j hi hj heq
      by_cases hne : i = j
      · exact hne
      · exfalso
        -- Removing element at index `i` via `l.eraseIdx i` still contains every `x < k + 1`!
        have hsub : ∀ x, x < k + 1 → x ∈ l.eraseIdx i := by
          intro x hx
          by_cases hxi : x = l[i]
          · subst hxi
            -- `l[j] = l[i]` and `j ≠ i`, so `l[j]` is still in `l.eraseIdx i`!
            have : l[j] ∈ l.eraseIdx i := by
              by_cases hltij : j < i
              · have hgj : j < (l.eraseIdx i).length := by
                  rw [List.length_eraseIdx_of_lt hi]; omega
                have hget : (l.eraseIdx i)[j] = l[j] := List.getElem_eraseIdx_of_lt hgj hltij
                rw [← hget]; exact List.getElem_mem hgj
              · have hgt : i < j := by omega
                have hgj : j - 1 < (l.eraseIdx i).length := by
                  rw [List.length_eraseIdx_of_lt hi]; omega
                have hget : (l.eraseIdx i)[j - 1] = l[j] := by
                  have := List.getElem_eraseIdx_of_ge hgj (by omega : i ≤ j - 1)
                  simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
                rw [← hget]; exact List.getElem_mem hgj
            rwa [heq]
          · -- `x ∈ l` at some index `m ≠ i`
            obtain ⟨m, hm, hgetm⟩ := List.getElem_of_mem (hsurj x hx)
            have hmi : m ≠ i := fun h => hxi (by subst h; exact hgetm.symm)
            by_cases hltmi : m < i
            · have hgm : m < (l.eraseIdx i).length := by
                rw [List.length_eraseIdx_of_lt hi]; omega
              have hget : (l.eraseIdx i)[m] = l[m] := List.getElem_eraseIdx_of_lt hgm hltmi
              rw [← hgetm, ← hget]; exact List.getElem_mem hgm
            · have hgm : m - 1 < (l.eraseIdx i).length := by
                rw [List.length_eraseIdx_of_lt hi]; omega
              have hget : (l.eraseIdx i)[m - 1] = l[m] := by
                have := List.getElem_eraseIdx_of_ge hgm (by omega : i ≤ m - 1)
                simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using this
              rw [← hgetm, ← hget]; exact List.getElem_mem hgm
        have hbad := le_length_of_forall_lt_mem (k + 1) (l.eraseIdx i) hsub
        rw [List.length_eraseIdx_of_lt hi] at hbad
        omega
    exact ⟨hnodup, hlt⟩

theorem checkPerm19_bijective {perm : List Nat} (h : checkPerm19 perm = true) :
    (∀ a, a < 19 → applyPerm perm a < 19) ∧
    (∀ a b, a < 19 → b < 19 → applyPerm perm a = applyPerm perm b → a = b) := by
  simp [checkPerm19] at h
  rcases h with ⟨hlen, hall⟩
  have hsurj : ∀ x, x < 19 → x ∈ perm := fun x hx => hall x hx
  have ⟨hnodup, hlt⟩ := nodup_and_lt_of_surj 19 perm hlen hsurj
  constructor
  · intro a ha
    have ha' : a < perm.length := by omega
    simp only [applyPerm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', Option.getD_some]
    exact hlt perm[a] (List.getElem_mem ha')
  · intro a b ha hb heq
    have ha' : a < perm.length := by omega
    have hb' : b < perm.length := by omega
    simp only [applyPerm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
      List.getElem?_eq_getElem hb', Option.getD_some] at heq
    exact hnodup a b ha' hb' heq

theorem checkPerm19_inj {perm : List Nat} {L : Nat → Nat}
    (hp : checkPerm19 perm = true) (hL : Inj19 L) :
    Inj19 (fun x => L (applyPerm perm x)) := by
  have ⟨hlt, hinj⟩ := checkPerm19_bijective hp
  intro a b ha hb heq
  exact hinj a b ha hb (hL _ _ (hlt a ha) (hlt b hb) heq)

-- ============================================================================
-- 2. Lazy slot expansion and matching concrete states
-- ============================================================================

def expandSlot (L : Nat → Nat) : Slot → List Nat
  | .s a => [L a]
  | .p a b => if L b < L a then [L a, L b] else [L b, L a]

def expandPile (L : Nat → Nat) (pl : List Slot) : List Nat :=
  pl.flatMap (expandSlot L)

theorem expandSlot_length (L : Nat → Nat) : ∀ sl : Slot,
    (expandSlot L sl).length = match sl with | .s _ => 1 | .p _ _ => 2
  | .s _ => rfl
  | .p a b => by by_cases h : L b < L a <;> simp [expandSlot, h]

theorem expandPile_length (L : Nat → Nat) : ∀ pl : List Slot,
    (expandPile L pl).length = pileLogicalLen pl
  | [] => rfl
  | .s a :: r => by
    change (expandSlot L (.s a) ++ expandPile L r).length = 1 + pileLogicalLen r
    rw [List.length_append, expandSlot_length, expandPile_length L r]
  | .p a b :: r => by
    change (expandSlot L (.p a b) ++ expandPile L r).length = 2 + pileLogicalLen r
    rw [List.length_append, expandSlot_length, expandPile_length L r]

theorem expandSlot_pair_symm (L : Nat → Nat) {a b : Nat} (hne : L a ≠ L b) :
    expandSlot L (.p b a) = expandSlot L (.p a b) := by
  unfold expandSlot
  by_cases h : L b < L a
  · have h' : ¬ (L a < L b) := by omega
    simp [h, h']
  · have h' : L a < L b := by omega
    simp [h, h']

theorem checkSlotIso_sound {L : Nat → Nat} {perm : List Nat} {cs es : Slot}
    (hiso : checkSlotIso perm cs es = true)
    (hpair_ne : ∀ a b, es = .p a b → L a ≠ L b) :
    expandSlot (fun x => L (applyPerm perm x)) cs = expandSlot L es := by
  cases cs with
  | s c =>
    cases es with
    | s e =>
      simp [checkSlotIso] at hiso
      simp [expandSlot, hiso]
    | p _ _ => simp [checkSlotIso] at hiso
  | p c1 c2 =>
    cases es with
    | s _ => simp [checkSlotIso] at hiso
    | p e1 e2 =>
      simp [checkSlotIso] at hiso
      cases hiso with
      | inl h =>
        rcases h with ⟨h1, h2⟩
        simp [expandSlot, h1, h2]
      | inr h =>
        rcases h with ⟨h1, h2⟩
        have hne := hpair_ne e1 e2 rfl
        have := expandSlot_pair_symm L hne
        simpa [expandSlot, h1, h2] using this

theorem checkPileIso_sound {L : Nat → Nat} {perm : List Nat} :
    ∀ {cp ep : List Slot},
      checkPileIso perm cp ep = true →
      (∀ a b, Slot.p a b ∈ ep → L a ≠ L b) →
      expandPile (fun x => L (applyPerm perm x)) cp = expandPile L ep
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp [checkPileIso] at h
  | [], _ :: _, h, _ => by simp [checkPileIso] at h
  | c :: cr, e :: er, h, hne => by
    simp [checkPileIso] at h
    change expandSlot (fun x => L (applyPerm perm x)) c ++
           expandPile (fun x => L (applyPerm perm x)) cr =
           expandSlot L e ++ expandPile L er
    rw [checkSlotIso_sound h.1 (fun a b heq => hne a b (by subst heq; exact List.mem_cons_self ..)),
        checkPileIso_sound h.2 (fun a b hm => hne a b (List.mem_cons_of_mem _ hm))]

theorem expandPile_append (L : Nat → Nat) (p1 p2 : List Slot) :
    expandPile L (p1 ++ p2) = expandPile L p1 ++ expandPile L p2 := by
  simp [expandPile, List.flatMap_append]

-- ============================================================================
-- 3. Semantic model of an infinite run staying in `phases`
-- ============================================================================

/-- 0-based position of card `m` in concrete pile `pl`. -/
def concretePos (m : Nat) : List Nat → Option Nat
  | [] => none
  | x :: r => if x == m then some 0 else (concretePos m r).map (· + 1)

/-- Concrete state `s` realizes reduced vector `v` with permanent maxima `M`. -/
def StateHasVec (s : State) (M : Nat × Nat × Nat) (v : Vec6) : Prop :=
  s.1.length = v.1 ∧ s.2.1.length = v.2.1 ∧ s.2.2.length = v.2.2.1 ∧
  concretePos M.1 s.1 = some v.2.2.2.1 ∧
  concretePos M.2.1 s.2.1 = some v.2.2.2.2.1 ∧
  concretePos M.2.2 s.2.2 = some v.2.2.2.2.2

/-- An infinite all-active 3-player War trajectory with permanent maxima `M`
    staying in `phases` starting at phase `ph0`. -/
structure PhaseRun (phases : List Vec6 × List Vec6 × List Vec6)
    (M : Nat × Nat × Nat) (ph0 : Nat) (f : Nat → State) : Prop where
  hstep : ∀ t, roundStep (f t) = some (f (t + 1))
  hvec : ∀ t, ∃ v, StateHasVec (f t) M v ∧ (getPhase phases ((ph0 + t) % 3)).contains v = true
  hmax0 : ∀ t x, x ∈ (f t).1 → x ≠ M.1 → x < M.1
  hmax1 : ∀ t x, x ∈ (f t).2.1 → x ≠ M.2.1 → x < M.2.1
  hmax2 : ∀ t x, x ∈ (f t).2.2 → x ≠ M.2.2 → x < M.2.2
  hwin0 : ∀ t a pa b pb c pc, f t = (a :: pa, b :: pb, c :: pc) → a = M.1 → roundWinner a b c = 0
  hwin1 : ∀ t a pa b pb c pc, f t = (a :: pa, b :: pb, c :: pc) → b = M.2.1 → roundWinner a b c = 1
  hwin2 : ∀ t a pa b pb c pc, f t = (a :: pa, b :: pb, c :: pc) → c = M.2.2 → roundWinner a b c = 2

/-- Shifting a `PhaseRun` forward by 1 round advances the phase by 1 mod 3. -/
theorem PhaseRun.shift {phases M ph0 f} (hr : PhaseRun phases M ph0 f) :
    PhaseRun phases M ((ph0 + 1) % 3) (fun t => f (t + 1)) where
  hstep t := hr.hstep (t + 1)
  hvec t := by
    obtain ⟨v, hv, hph⟩ := hr.hvec (t + 1)
    refine ⟨v, hv, ?_⟩
    have hmod : ((ph0 + 1) % 3 + t) % 3 = (ph0 + (t + 1)) % 3 := by omega
    rw [hmod]
    exact hph
  hmax0 t := hr.hmax0 (t + 1)
  hmax1 t := hr.hmax1 (t + 1)
  hmax2 t := hr.hmax2 (t + 1)
  hwin0 t := hr.hwin0 (t + 1)
  hwin1 t := hr.hwin1 (t + 1)
  hwin2 t := hr.hwin2 (t + 1)

/-- Concrete position of `L m` in `expandPile L pl` matches `findMxPosAux m 0 pl`
    when `L` is injective on the labels in `pl`. -/
theorem concretePos_expandPile (L : Nat → Nat) (m : Nat) :
    ∀ (pl : List Slot) (off pos : Nat),
      (∀ x ∈ pileLabels pl, x ≠ m → L x ≠ L m) →
      findMxPosAux m off pl = some pos →
      concretePos (L m) (expandPile L pl) = some (pos - off) ∧ off ≤ pos := by
  intro pl
  induction pl with
  | nil => intro _ _ _ h; simp [findMxPosAux] at h
  | cons sl rest ih =>
    intro off pos hne hfind
    cases sl with
    | s a =>
      simp only [findMxPosAux] at hfind
      by_cases ham : a == m
      · have hameq : a = m := eq_of_beq ham
        subst hameq
        simp at hfind
        subst hfind
        simp [expandPile, expandSlot, concretePos]
      · simp [ham] at hfind
        have hne_am : a ≠ m := fun h => ham (by subst h; simp)
        have hLne : L a ≠ L m := hne a (by simp [pileLabels]) hne_am
        have hrec := ih (off + 1) pos (fun x hx => hne x (by simp [pileLabels, hx])) hfind
        rcases hrec with ⟨hpos, hle⟩
        have hbeq : (L a == L m) = false := beq_false_of_ne hLne
        change concretePos (L m) (L a :: expandPile L rest) = some (pos - off) ∧ off ≤ pos
        simp only [concretePos, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hpos]
        exact ⟨by simp only [Option.map]; congr 1; omega, by omega⟩
    | p a b =>
      simp only [findMxPosAux] at hfind
      by_cases hab : a == m || b == m
      · simp [hab] at hfind
      · simp [hab] at hfind
        have hna : a ≠ m := fun h => by subst h; simp at hab
        have hnb : b ≠ m := fun h => by subst h; simp at hab
        have hLa : L a ≠ L m := hne a (by simp [pileLabels]) hna
        have hLb : L b ≠ L m := hne b (by simp [pileLabels]) hnb
        have hrec := ih (off + 2) pos (fun x hx => hne x (by simp [pileLabels, hx])) hfind
        rcases hrec with ⟨hpos, hle⟩
        have hba : (L a == L m) = false := beq_false_of_ne hLa
        have hbb : (L b == L m) = false := beq_false_of_ne hLb
        change concretePos (L m) (expandSlot L (.p a b) ++ expandPile L rest) =
               some (pos - off) ∧ off ≤ pos
        unfold expandSlot
        by_cases hlt : L b < L a <;>
          (simp only [hlt, ↓reduceIte, List.cons_append, List.nil_append, concretePos, hba, hbb,
            Bool.false_eq_true];
           rw [hpos];
           exact ⟨by simp only [Option.map]; congr 1; omega, by omega⟩)

/-- `StateHasVec` is uniquely determined by `(s, M)`. -/
theorem StateHasVec.unique {s M v1 v2} (h1 : StateHasVec s M v1) (h2 : StateHasVec s M v2) :
    v1 = v2 := by
  rcases v1 with ⟨a1, b1, c1, i1, j1, k1⟩
  rcases v2 with ⟨a2, b2, c2, i2, j2, k2⟩
  simp only [StateHasVec] at h1 h2
  rcases h1 with ⟨ha1, hb1, hc1, hi1, hj1, hk1⟩
  rcases h2 with ⟨ha2, hb2, hc2, hi2, hj2, hk2⟩
  have ea : a1 = a2 := by omega
  have eb : b1 = b2 := by omega
  have ec : c1 = c2 := by omega
  have ei : i1 = i2 := Option.some.inj (hi1.symm.trans hi2)
  have ej : j1 = j2 := Option.some.inj (hj1.symm.trans hj2)
  have ek : k1 = k2 := Option.some.inj (hk1.symm.trans hk2)
  subst ea; subst eb; subst ec; subst ei; subst ej; subst ek; rfl

/-- `concretePos` on `pa ++ [m, x, y]` when `m ∉ pa`. -/
theorem concretePos_append_not_mem {m : Nat} :
    ∀ (pa tail : List Nat), m ∉ pa →
      concretePos m (pa ++ tail) = (concretePos m tail).map (· + pa.length)
  | [], tail, _ => by
    simp only [List.nil_append, List.length_nil]
    cases concretePos m tail <;> simp
  | x :: r, tail, hnm => by
    have hne : x ≠ m := fun h => hnm (by subst h; exact List.mem_cons_self ..)
    have hbeq : (x == m) = false := beq_false_of_ne hne
    have hnm' : m ∉ r := fun h => hnm (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, concretePos, hbeq, Bool.false_eq_true, ↓reduceIte,
      concretePos_append_not_mem r tail hnm']
    cases concretePos m tail <;> simp [Nat.add_assoc]

theorem concretePos_append_of_some {m : Nat} :
    ∀ (pa tail : List Nat) (i : Nat),
      concretePos m pa = some i → concretePos m (pa ++ tail) = some i
  | [], _, _, h => by simp [concretePos] at h
  | x :: r, tail, i, h => by
    simp only [concretePos] at h
    by_cases hxm : x == m
    · simp [hxm] at h
      subst h
      simp [concretePos, hxm]
    · simp [hxm] at h
      rcases h with ⟨j, hj, rfl⟩
      simp [concretePos, hxm, concretePos_append_of_some r tail j hj]

/-- Exact relation between one concrete `roundStep` and `relaxedStep` on `Vec6`. -/
theorem roundStep_relaxedStep {a b c : Nat} {pa pb pc : List Nat} {M : Nat × Nat × Nat}
    {v : Vec6} {s' : State} {v' : Vec6}
    (hv : StateHasVec (a :: pa, b :: pb, c :: pc) M v)
    (hstep : roundStep (a :: pa, b :: pb, c :: pc) = some s')
    (hv' : StateHasVec s' M v')
    (hndA : a = M.1 → M.1 ∉ pa)
    (hndB : b = M.2.1 → M.2.1 ∉ pb)
    (hndC : c = M.2.2 → M.2.2 ∉ pc)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw0 : a = M.1 → roundWinner a b c = 0)
    (hw1 : b = M.2.1 → roundWinner a b c = 1)
    (hw2 : c = M.2.2 → roundWinner a b c = 2)
    (hs'3 : 3 ≤ s'.1.length ∧ 3 ≤ s'.2.1.length ∧ 3 ≤ s'.2.2.length) :
    relaxedStep v (roundWinner a b c) = some v' := by
  rcases v with ⟨s0, s1, s2, i0, i1, i2⟩
  simp only [StateHasVec] at hv
  rcases hv with ⟨hs0, hs1, hs2, hi0, hi1, hi2⟩
  simp only [List.length_cons] at hs0 hs1 hs2
  have hcheckPos : ∀ (x : Nat) (px : List Nat) (mx i : Nat),
      concretePos mx (x :: px) = some i → (i = 0 ↔ x = mx) ∧ (i ≠ 0 → concretePos mx px = some (i - 1)) := by
    intro x px mx i hp
    simp only [concretePos] at hp
    by_cases hxm : x == mx
    · have hxmeq : x = mx := eq_of_beq hxm
      simp [hxm] at hp
      subst hp; subst hxmeq
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
    · have hne : x ≠ mx := fun h => hxm (by subst h; simp)
      simp [hxm] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact ⟨⟨fun h => absurd h (Nat.succ_ne_zero j), fun h => absurd h hne⟩,
             fun _ => by simpa using hj⟩
  have ⟨h0_iff, h0_tl⟩ := hcheckPos a pa M.1 i0 hi0
  have ⟨h1_iff, h1_tl⟩ := hcheckPos b pb M.2.1 i1 hi1
  have ⟨h2_iff, h2_tl⟩ := hcheckPos c pc M.2.2 i2 hi2
  let w := roundWinner a b c
  have hguard0 : ¬ (i0 = 0 ∧ w ≠ 0) := fun ⟨h, hne⟩ => hne (hw0 (h0_iff.mp h))
  have hguard1 : ¬ (i1 = 0 ∧ w ≠ 1) := fun ⟨h, hne⟩ => hne (hw1 (h1_iff.mp h))
  have hguard2 : ¬ (i2 = 0 ∧ w ≠ 2) := fun ⟨h, hne⟩ => hne (hw2 (h2_iff.mp h))
  have hsort_head : ∀ (x y z : Nat), roundWinner x y z = 0 → ∃ u v, sortDesc3 x y z = [x, u, v] := by
    intro x y z h
    simp only [roundWinner] at h
    split at h
    · rename_i hlt; unfold sortDesc3
      by_cases hyz : y ≥ z
      · exact ⟨y, z, by simp [Nat.le_of_lt hlt.1, hyz]⟩
      · exact ⟨z, y, by simp [Nat.le_of_lt hlt.1, hyz, Nat.le_of_lt hlt.2]⟩
    · split at h <;> simp at h
  have hsort_head1 : ∀ (x y z : Nat), roundWinner x y z = 1 → ∃ u v, sortDesc3 x y z = [y, u, v] := by
    intro x y z h
    simp only [roundWinner] at h
    split at h
    · simp at h
    · split at h
      · rename_i _ hlt; unfold sortDesc3
        have hnot : ¬ (x ≥ y) := by omega
        by_cases hxz : x ≥ z
        · exact ⟨x, z, by simp [hnot, hxz]⟩
        · exact ⟨z, x, by simp [hnot, hxz, Nat.le_of_lt hlt.2]⟩
      · simp at h
  have hsort_head2 : ∀ (x y z : Nat), x ≠ y → x ≠ z → y ≠ z →
      roundWinner x y z = 2 → ∃ u v, sortDesc3 x y z = [z, u, v] := by
    intro x y z hxy_ne hxz_ne hyz_ne h
    simp only [roundWinner] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2; unfold sortDesc3
        by_cases hxy : x ≥ y
        · have h2' : ¬ (x ≥ z) := fun hxz => h1 ⟨by omega, by omega⟩
          have h1' : ¬ (y ≥ z) := by omega
          exact ⟨x, y, by simp [hxy, h1', h2']⟩
        · have h2' : ¬ (y ≥ z) := fun hyz => h2 ⟨by omega, by omega⟩
          have h1' : ¬ (x ≥ z) := by omega
          exact ⟨y, x, by simp [hxy, h1', h2']⟩
  have hsort_len : (sortDesc3 a b c).length = 3 := by
    unfold sortDesc3; repeat (split <;> try rfl)
  -- Compute StateHasVec s' M nv explicitly for w = 0, 1, 2
  have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 := by
    simp only [w, roundWinner]; split; exact Or.inl rfl; split; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  -- Helper to finish once we know `StateHasVec s' M nv`
  have hrelaxed_ok :
      let ns0 := if w == 0 then s0 + 2 else s0 - 1
      let ns1 := if w == 1 then s1 + 2 else s1 - 1
      let ns2 := if w == 2 then s2 + 2 else s2 - 1
      let ni0 := if i0 == 0 then s0 - 1 else i0 - 1
      let ni1 := if i1 == 0 then s1 - 1 else i1 - 1
      let ni2 := if i2 == 0 then s2 - 1 else i2 - 1
      StateHasVec s' M (ns0, ns1, ns2, ni0, ni1, ni2) →
      relaxedStep (s0, s1, s2, i0, i1, i2) w = some v' := by
    intro ns0 ns1 ns2 ni0 ni1 ni2 hnv
    have hveq : (ns0, ns1, ns2, ni0, ni1, ni2) = v' := StateHasVec.unique hnv hv'
    rw [← hveq]
    simp only [relaxedStep]
    have hg : ((i0 == 0 && w != 0) || (i1 == 0 && w != 1) || (i2 == 0 && w != 2)) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases h : i0 = 0
        · exact Or.inr (hw0 (h0_iff.mp h))
        · exact Or.inl h
      · by_cases h : i1 = 0
        · exact Or.inr (hw1 (h1_iff.mp h))
        · exact Or.inl h
      · by_cases h : i2 = 0
        · exact Or.inr (hw2 (h2_iff.mp h))
        · exact Or.inl h
    have hsz : (ns0 < 3 || ns1 < 3 || ns2 < 3) = false := by
      rcases hnv with ⟨e0, e1, e2, _, _, _⟩
      dsimp only at e0 e1 e2
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    have hsz' : ((if w == 0 then s0 + 2 else s0 - 1) < 3 ||
                 (if w == 1 then s1 + 2 else s1 - 1) < 3 ||
                 (if w == 2 then s2 + 2 else s2 - 1) < 3) = false := hsz
    simp only [hg, hsz', Bool.false_eq_true, ↓reduceIte]
    rfl
  apply hrelaxed_ok
  rcases hw_cases with hw | hw | hw
  · -- w = 0
    have hw' : roundWinner a b c = 0 := hw
    simp only [roundStep, hw', beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨u, q, htr⟩ := hsort_head a b c hw
    have hi1_ne : i1 ≠ 0 := fun h => by have := hw1 (h1_iff.mp h); omega
    have hi2_ne : i2 ≠ 0 := fun h => by have := hw2 (h2_iff.mp h); omega
    refine ⟨by simp [hw, hsort_len]; omega, by simp [hw]; omega, by simp [hw]; omega, ?_, ?_, ?_⟩
    · by_cases hi0z : i0 = 0
      · have haM : a = M.1 := h0_iff.mp hi0z
        rw [htr, concretePos_append_not_mem pa [a, u, q] (hndA haM)]
        simp [hi0z, concretePos, haM]; omega
      · simp [hi0z, concretePos_append_of_some pa (sortDesc3 a b c) (i0 - 1) (h0_tl hi0z)]
    · simp [hi1_ne, h1_tl hi1_ne]
    · simp [hi2_ne, h2_tl hi2_ne]
  · -- w = 1
    have hw' : roundWinner a b c = 1 := hw
    simp only [roundStep, hw', show (1 == 0) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨u, q, htr⟩ := hsort_head1 a b c hw
    have hi0_ne : i0 ≠ 0 := fun h => by have := hw0 (h0_iff.mp h); omega
    have hi2_ne : i2 ≠ 0 := fun h => by have := hw2 (h2_iff.mp h); omega
    refine ⟨by simp [hw]; omega, by simp [hw, hsort_len]; omega, by simp [hw]; omega, ?_, ?_, ?_⟩
    · simp [hi0_ne, h0_tl hi0_ne]
    · by_cases hi1z : i1 = 0
      · have hbM : b = M.2.1 := h1_iff.mp hi1z
        rw [htr, concretePos_append_not_mem pb [b, u, q] (hndB hbM)]
        simp [hi1z, concretePos, hbM]; omega
      · simp [hi1z, concretePos_append_of_some pb (sortDesc3 a b c) (i1 - 1) (h1_tl hi1z)]
    · simp [hi2_ne, h2_tl hi2_ne]
  · -- w = 2
    have hw' : roundWinner a b c = 2 := hw
    simp only [roundStep, hw', show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨u, q, htr⟩ := hsort_head2 a b c hab hac hbc hw
    have hi0_ne : i0 ≠ 0 := fun h => by have := hw0 (h0_iff.mp h); omega
    have hi1_ne : i1 ≠ 0 := fun h => by have := hw1 (h1_iff.mp h); omega
    refine ⟨by simp [hw]; omega, by simp [hw]; omega, by simp [hw, hsort_len]; omega, ?_, ?_, ?_⟩
    · simp [hi0_ne, h0_tl hi0_ne]
    · simp [hi1_ne, h1_tl hi1_ne]
    · by_cases hi2z : i2 = 0
      · have hcM : c = M.2.2 := h2_iff.mp hi2z
        rw [htr, concretePos_append_not_mem pc [c, u, q] (hndC hcM)]
        simp [hi2z, concretePos, hcM]; omega
      · simp [hi2z, concretePos_append_of_some pc (sortDesc3 a b c) (i2 - 1) (h2_tl hi2z)]

-- ============================================================================
-- 4A. Metadata check, `MatchesNode`, `checkIso_sound`, `checkWellFormed_sound`
-- ============================================================================

/-- Decidable metadata check: every node has `phase < 3` and every `coreGt` edge
    connects two distinct labels in `0..18`. -/
def checkNodeMeta (nd : CertNode) : Bool :=
  nd.phase < 3 && nd.coreGt.all fun e => e.1 < 19 && e.2 < 19 && e.1 != e.2

def allNodesMeta (chunks : Array (Array CertNode)) : Bool :=
  chunks.toList.all fun arr => arr.toList.all checkNodeMeta

theorem getChunked_meta {chunks : Array (Array CertNode)} {idx : Nat} {nd : CertNode}
    (hmeta : allNodesMeta chunks = true) (hget : getChunked chunks idx = some nd) :
    checkNodeMeta nd = true := by
  simp only [getChunked] at hget
  split at hget
  · split at hget
    · simp only [Option.some.injEq] at hget
      subst hget
      simp only [allNodesMeta, List.all_eq_true] at hmeta
      exact hmeta _ (Array.getElem_mem_toList _) _ (Array.getElem_mem_toList _)
    · simp at hget
  · simp at hget

theorem checkCorePaths_sound {edges : List (Nat × Nat)} {perm : List Nat} {L : Nat → Nat}
    (hp : checkPerm19 perm = true) (hL : Inj19 L) (he : SatEdges L edges) :
    ∀ {cs : List (Nat × Nat)} {paths : List (List Nat)},
      checkCorePaths edges perm cs paths = true →
      (∀ e ∈ cs, e.1 < 19 ∧ e.2 < 19 ∧ e.1 ≠ e.2) →
      SatEdges (fun x => L (applyPerm perm x)) cs
  | [], [], _, _ => fun _ _ hm => by simp at hm
  | _ :: _, [], h, _ => by simp [checkCorePaths] at h
  | [], _ :: _, h, _ => by simp [checkCorePaths] at h
  | (ca, cb) :: cs, p :: ps, h, hstrict => by
    simp only [checkCorePaths, Bool.and_eq_true] at h
    intro a b hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      have ⟨ha19, hb19, hne⟩ := hstrict (ca, cb) (List.mem_cons_self ..)
      have ⟨_, hpinj⟩ := checkPerm19_bijective hp
      have hpne : applyPerm perm ca ≠ applyPerm perm cb :=
        fun heq => hne (hpinj ca cb ha19 hb19 heq)
      exact checkPath_sound_of_ne he h.1 hpne
    · exact checkCorePaths_sound hp hL he h.2
        (fun e' hm'' => hstrict e' (List.mem_cons_of_mem _ hm'')) a b hm'

/-- A concrete state `s` with permanent maxima `M` matches DAG node `nd` under labeling `L`. -/
structure MatchesNode (L : Nat → Nat) (M : Nat × Nat × Nat) (nd : CertNode) (s : State) : Prop where
  hinj : Inj19 L
  hmx0 : L nd.mx.1 = M.1
  hmx1 : L nd.mx.2.1 = M.2.1
  hmx2 : L nd.mx.2.2 = M.2.2
  hp0 : expandPile L nd.piles.1 = s.1
  hp1 : expandPile L nd.piles.2.1 = s.2.1
  hp2 : expandPile L nd.piles.2.2 = s.2.2
  hedges : SatEdges L nd.coreGt

theorem checkIso_sound {L : Nat → Nat} {M : Nat × Nat × Nat} {ch : CertNode} {perm : List Nat}
    {expPiles : List Slot × List Slot × List Slot} {expMx : Nat × Nat × Nat}
    {expPhase : Nat} {edges : List (Nat × Nat)} {paths : List (List Nat)} {s : State}
    (hiso : checkIso ch perm expPiles expMx expPhase edges paths = true)
    (hmeta : checkNodeMeta ch = true)
    (hL : Inj19 L) (he : SatEdges L edges)
    (hmx0 : L expMx.1 = M.1) (hmx1 : L expMx.2.1 = M.2.1) (hmx2 : L expMx.2.2 = M.2.2)
    (hp0 : expandPile L expPiles.1 = s.1)
    (hp1 : expandPile L expPiles.2.1 = s.2.1)
    (hp2 : expandPile L expPiles.2.2 = s.2.2)
    (hne0 : ∀ a b, Slot.p a b ∈ expPiles.1 → L a ≠ L b)
    (hne1 : ∀ a b, Slot.p a b ∈ expPiles.2.1 → L a ≠ L b)
    (hne2 : ∀ a b, Slot.p a b ∈ expPiles.2.2 → L a ≠ L b) :
    MatchesNode (fun x => L (applyPerm perm x)) M ch s ∧ ch.phase = expPhase := by
  simp only [checkIso, Bool.and_eq_true, beq_iff_eq] at hiso
  rcases hiso with ⟨⟨⟨⟨⟨⟨⟨⟨hperm, hph⟩, hm0⟩, hm1⟩, hm2⟩, hi0⟩, hi1⟩, hi2⟩, hcp⟩
  simp only [checkNodeMeta, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne] at hmeta
  have hstrict : ∀ e ∈ ch.coreGt, e.1 < 19 ∧ e.2 < 19 ∧ e.1 ≠ e.2 := by
    intro e hm
    have := hmeta.2 e hm
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨⟨checkPerm19_inj hperm hL, ?_, ?_, ?_, ?_, ?_, ?_,
           checkCorePaths_sound hperm hL he hcp hstrict⟩, hph⟩
  · rw [hm0, hmx0]
  · rw [hm1, hmx1]
  · rw [hm2, hmx2]
  · rw [checkPileIso_sound hi0 hne0, hp0]
  · rw [checkPileIso_sound hi1 hne1, hp1]
  · rw [checkPileIso_sound hi2 hne2, hp2]

/-- Membership in `expandPile L pl` corresponds to labels in `pileLabels pl`. -/
theorem mem_expandPile_iff (L : Nat → Nat) :
    ∀ (pl : List Slot) (y : Nat), y ∈ expandPile L pl ↔ ∃ a ∈ pileLabels pl, L a = y
  | [], y => by simp [expandPile, pileLabels]
  | .s a :: r, y => by
    change y ∈ L a :: expandPile L r ↔ ∃ x ∈ a :: pileLabels r, L x = y
    simp only [List.mem_cons, mem_expandPile_iff L r]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩
  | .p a b :: r, y => by
    change y ∈ expandSlot L (.p a b) ++ expandPile L r ↔ ∃ x ∈ a :: b :: pileLabels r, L x = y
    simp only [List.mem_append, List.mem_cons, mem_expandPile_iff L r]
    unfold expandSlot
    by_cases h : L b < L a
    · simp only [h, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((rfl | rfl) | ⟨x, hx, rfl⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨x, Or.inr (Or.inr hx), rfl⟩
      · rintro ⟨x, rfl | rfl | hx, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨x, hx, rfl⟩
    · simp only [h, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((rfl | rfl) | ⟨x, hx, rfl⟩)
        · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr (Or.inr hx), rfl⟩
      · rintro ⟨x, rfl | rfl | hx, rfl⟩
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨x, hx, rfl⟩

/-- `Nodup` from index-injectivity. -/
theorem nodup_of_getElem_inj :
    ∀ (l : List Nat),
      (∀ i j, (hi : i < l.length) → (hj : j < l.length) → l[i] = l[j] → i = j) →
      l.Nodup
  | [], _ => List.nodup_nil
  | x :: r, hinj => by
    rw [List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have h0 := hinj 0 (j + 1) (by simp) (by simp; omega) (by simpa using hget.symm)
      omega
    · apply nodup_of_getElem_inj r
      intro i j hi hj heq
      have h := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using heq)
      omega

/-- If `pileLabels pl` is `Nodup` with all labels `< 19` and `Inj19 L`, then `expandPile L pl` is `Nodup`. -/
theorem nodup_expandPile {L : Nat → Nat} (hL : Inj19 L) :
    ∀ (pl : List Slot),
      (pileLabels pl).Nodup →
      (∀ x ∈ pileLabels pl, x < 19) →
      (expandPile L pl).Nodup
  | [], _, _ => List.nodup_nil
  | .s a :: r, hnd, hlt => by
    simp only [pileLabels, List.nodup_cons] at hnd
    change (L a :: expandPile L r).Nodup
    rw [List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x, hx, heq⟩ := (mem_expandPile_iff L r (L a)).mp hm
      have ha19 : a < 19 := hlt a (by simp [pileLabels])
      have hx19 : x < 19 := hlt x (by simp [pileLabels, hx])
      have hxa : x = a := hL x a hx19 ha19 heq
      exact hnd.1 (hxa ▸ hx)
    · exact nodup_expandPile hL r hnd.2 (fun x hx => hlt x (by simp [pileLabels, hx]))
  | .p a b :: r, hnd, hlt => by
    simp only [pileLabels, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hab, ha_r⟩, hb_r, hr_nd⟩
    have ha19 : a < 19 := hlt a (by simp [pileLabels])
    have hb19 : b < 19 := hlt b (by simp [pileLabels])
    have hLab : L a ≠ L b := fun heq => hab (hL a b ha19 hb19 heq)
    have hnot_a : L a ∉ expandPile L r := by
      intro hm
      obtain ⟨x, hx, heq⟩ := (mem_expandPile_iff L r (L a)).mp hm
      have hx19 : x < 19 := hlt x (by simp [pileLabels, hx])
      exact ha_r (hL x a hx19 ha19 heq ▸ hx)
    have hnot_b : L b ∉ expandPile L r := by
      intro hm
      obtain ⟨x, hx, heq⟩ := (mem_expandPile_iff L r (L b)).mp hm
      have hx19 : x < 19 := hlt x (by simp [pileLabels, hx])
      exact hb_r (hL x b hx19 hb19 heq ▸ hx)
    have hr_exp : (expandPile L r).Nodup :=
      nodup_expandPile hL r hr_nd (fun x hx => hlt x (by simp [pileLabels, hx]))
    change (expandSlot L (.p a b) ++ expandPile L r).Nodup
    unfold expandSlot
    by_cases h : L b < L a
    · simp only [h, ↓reduceIte, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hLab, hnot_a⟩, hnot_b, hr_exp⟩
    · simp only [h, ↓reduceIte, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨Ne.symm hLab, hnot_b⟩, hnot_a, hr_exp⟩

/-- Every `.p a b` in a `Nodup` pile has `a ≠ b` and `a, b ∈ pileLabels pl`. -/
theorem pair_mem_pileLabels :
    ∀ {pl : List Slot} {a b : Nat},
      Slot.p a b ∈ pl →
      (pileLabels pl).Nodup →
      a ∈ pileLabels pl ∧ b ∈ pileLabels pl ∧ a ≠ b
  | [], _, _, hm, _ => by simp at hm
  | .s c :: r, a, b, hm, hnd => by
    simp only [List.mem_cons] at hm
    rcases hm with h | hm'
    · cases h
    · simp only [pileLabels, List.nodup_cons] at hnd
      have ⟨ha, hb, hne⟩ := pair_mem_pileLabels hm' hnd.2
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hne⟩
  | .p c d :: r, a, b, hm, hnd => by
    simp only [List.mem_cons] at hm
    simp only [pileLabels, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hm with h | hm'
    · cases h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), hnd.1.1⟩
    · have ⟨ha, hb, hne⟩ := pair_mem_pileLabels hm' hnd.2.2
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), hne⟩

/-- `findMxPosAux m off pl = some pos` implies `m ∈ pileLabels pl`. -/
theorem findMxPosAux_mem {m : Nat} :
    ∀ {pl : List Slot} {off pos : Nat},
      findMxPosAux m off pl = some pos → m ∈ pileLabels pl
  | [], _, _, h => by simp [findMxPosAux] at h
  | .s a :: r, off, pos, h => by
    simp only [findMxPosAux] at h
    by_cases ham : a == m
    · have hameq : a = m := eq_of_beq ham
      subst hameq; simp [pileLabels]
    · simp [ham] at h
      exact List.mem_cons_of_mem _ (findMxPosAux_mem h)
  | .p a b :: r, off, pos, h => by
    simp only [findMxPosAux] at h
    by_cases hab : a == m || b == m
    · simp [hab] at h
    · simp [hab] at h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (findMxPosAux_mem h))

/-- `pileLabels` distributes over `++`. -/
theorem pileLabels_append (p1 p2 : List Slot) :
    pileLabels (p1 ++ p2) = pileLabels p1 ++ pileLabels p2 := by
  induction p1 with
  | nil => rfl
  | cons sl r ih =>
    cases sl <;> simp [pileLabels, ih]

/-- All semantic consequences of `checkWellFormed nd = true` when `MatchesNode L M nd s`. -/
theorem checkWellFormed_sound {L : Nat → Nat} {M : Nat × Nat × Nat} {nd : CertNode} {s : State}
    (hwf : checkWellFormed nd = true) (hm : MatchesNode L M nd s) :
    StateHasVec s M (nd.lens.1, nd.lens.2.1, nd.lens.2.2, nd.mxPos.1, nd.mxPos.2.1, nd.mxPos.2.2) ∧
    (s.1 ++ s.2.1 ++ s.2.2).Nodup ∧
    (pileLabels nd.piles.1 ++ pileLabels nd.piles.2.1 ++ pileLabels nd.piles.2.2).Nodup ∧
    (∀ x ∈ pileLabels nd.piles.1 ++ pileLabels nd.piles.2.1 ++ pileLabels nd.piles.2.2, x < 19) := by
  rcases nd with ⟨id, ph, ⟨l0, l1, l2⟩, ⟨mp0, mp1, mp2⟩, ⟨mx0, mx1, mx2⟩, ⟨p0, p1, p2⟩, cg, rl⟩
  simp only [checkWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hmp0⟩, hmp1⟩, hmp2⟩, hlen⟩, hsurj⟩
  have ⟨hnodup_idx, hlt⟩ := nodup_and_lt_of_surj 19 (pileLabels p0 ++ pileLabels p1 ++ pileLabels p2) hlen hsurj
  have hnd_labs : (pileLabels p0 ++ pileLabels p1 ++ pileLabels p2).Nodup :=
    nodup_of_getElem_inj _ hnodup_idx
  have hnd_all_slots : (pileLabels (p0 ++ p1 ++ p2)).Nodup := by
    simpa [pileLabels_append, List.append_assoc] using hnd_labs
  have hlt_all_slots : ∀ x ∈ pileLabels (p0 ++ p1 ++ p2), x < 19 := by
    intro x hx
    exact hlt x (by simpa [pileLabels_append, List.append_assoc] using hx)
  have hnd_s : (s.1 ++ s.2.1 ++ s.2.2).Nodup := by
    have := nodup_expandPile hm.hinj (p0 ++ p1 ++ p2) hnd_all_slots hlt_all_slots
    simpa [expandPile_append, hm.hp0, hm.hp1, hm.hp2] using this
  have hmx0_19 : mx0 < 19 := hlt mx0 (by simp [findMxPosAux_mem hmp0])
  have hmx1_19 : mx1 < 19 := hlt mx1 (by simp [findMxPosAux_mem hmp1])
  have hmx2_19 : mx2 < 19 := hlt mx2 (by simp [findMxPosAux_mem hmp2])
  have hcp0 := concretePos_expandPile L mx0 p0 0 mp0
    (fun x hx hne heq => hne (hm.hinj x mx0 (hlt x (by simp [hx])) hmx0_19 heq)) hmp0
  have hcp1 := concretePos_expandPile L mx1 p1 0 mp1
    (fun x hx hne heq => hne (hm.hinj x mx1 (hlt x (by simp [hx])) hmx1_19 heq)) hmp1
  have hcp2 := concretePos_expandPile L mx2 p2 0 mp2
    (fun x hx hne heq => hne (hm.hinj x mx2 (hlt x (by simp [hx])) hmx2_19 heq)) hmp2
  have hvec : StateHasVec s M (l0, l1, l2, mp0, mp1, mp2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hm.hp0, expandPile_length, hl0]
    · rw [← hm.hp1, expandPile_length, hl1]
    · rw [← hm.hp2, expandPile_length, hl2]
    · rw [← hm.hmx0, ← hm.hp0]; simpa using hcp0.1
    · rw [← hm.hmx1, ← hm.hp1]; simpa using hcp1.1
    · rw [← hm.hmx2, ← hm.hp2]; simpa using hcp2.1
  exact ⟨hvec, hnd_s, hnd_labs, hlt⟩

-- ============================================================================
-- 4B. DAG node soundness (`dag_node_sound`) and root soundness (`checkRoot_sound`)
-- ============================================================================

def Vec6Min3 (v : Vec6) : Bool :=
  3 ≤ v.1 && 3 ≤ v.2.1 && 3 ≤ v.2.2.1

def PhasesMin3 (phases : List Vec6 × List Vec6 × List Vec6) : Bool :=
  phases.1.all Vec6Min3 && phases.2.1.all Vec6Min3 && phases.2.2.all Vec6Min3

theorem phasesMin3_getPhase {phases : List Vec6 × List Vec6 × List Vec6} {ph : Nat} {v : Vec6}
    (hm : PhasesMin3 phases = true) (hc : (getPhase phases ph).contains v = true) :
    3 ≤ v.1 ∧ 3 ≤ v.2.1 ∧ 3 ≤ v.2.2.1 := by
  simp only [PhasesMin3, Vec6Min3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  simp only [getPhase] at hc
  have hmem : v ∈ phases.1 ∨ v ∈ phases.2.1 ∨ v ∈ phases.2.2 := by
    split at hc
    · exact Or.inl (mem_of_contains_eq_true hc)
    · split at hc
      · exact Or.inr (Or.inl (mem_of_contains_eq_true hc))
      · exact Or.inr (Or.inr (mem_of_contains_eq_true hc))
  rcases hmem with h | h | h
  · have := hm.1.1 v h; exact ⟨this.1.1, this.1.2, this.2⟩
  · have := hm.1.2 v h; exact ⟨this.1.1, this.1.2, this.2⟩
  · have := hm.2 v h; exact ⟨this.1.1, this.1.2, this.2⟩

theorem nodup_three_heads {a b c : Nat} {pa pb pc : List Nat}
    (h : ((a :: pa) ++ (b :: pb) ++ (c :: pc)).Nodup) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∉ pa ∧ b ∉ pb ∧ c ∉ pc := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at h
  rcases h with ⟨⟨⟨ha_pa, _⟩, ⟨hb_pb, _⟩, h01⟩, ⟨hc_pc, _⟩, h012⟩
  have hab : a ≠ b := fun heq => h01 a (Or.inl rfl) b (Or.inl rfl) heq
  have hac : a ≠ c := fun heq => h012 a (Or.inl (Or.inl rfl)) c (Or.inl rfl) heq
  have hbc : b ≠ c := fun heq => h012 b (Or.inr (Or.inl rfl)) c (Or.inl rfl) heq
  exact ⟨hab, hac, hbc, ha_pa, hb_pb, hc_pc⟩

theorem nodup_split3 {l0 l1 l2 : List Nat} (h : (l0 ++ l1 ++ l2).Nodup) :
    l0.Nodup ∧ l1.Nodup ∧ l2.Nodup := by
  simp only [List.nodup_append] at h
  exact ⟨h.1.1, h.1.2.1, h.2.1⟩

theorem pair_L_ne_of_nodup {L : Nat → Nat} (hL : Inj19 L) {pl : List Slot}
    (hnd : (pileLabels pl).Nodup) (hlt : ∀ x ∈ pileLabels pl, x < 19) :
    ∀ a b, Slot.p a b ∈ pl → L a ≠ L b := by
  intro a b hm heq
  have ⟨ha, hb, hne⟩ := pair_mem_pileLabels hm hnd
  exact hne (hL a b (hlt a ha) (hlt b hb) heq)

/-- Helper: `sortDesc3` when `w` is the winner among distinct `a, b, c`. -/
theorem sortDesc3_eq_winner {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (ew o0 o1 : Nat),
      ((roundWinner a b c = 0 ∧ ew = a ∧ o0 = b ∧ o1 = c) ∨
       (roundWinner a b c = 1 ∧ ew = b ∧ o0 = a ∧ o1 = c) ∨
       (roundWinner a b c = 2 ∧ ew = c ∧ o0 = a ∧ o1 = b)) →
      o0 < ew ∧ o1 < ew ∧
      sortDesc3 a b c = (if o1 < o0 then [ew, o0, o1] else [ew, o1, o0]) := by
  intro ew o0 o1 h
  rcases h with ⟨hw, hew, ho0, ho1⟩ | ⟨hw, hew, ho0, ho1⟩ | ⟨hw, hew, ho0, ho1⟩
  · -- w = 0: a > b and a > c
    rw [hew, ho0, ho1]
    simp only [roundWinner] at hw
    have hgt : a > b ∧ a > c := by
      split at hw; · assumption
      · split at hw <;> simp at hw
    refine ⟨hgt.1, hgt.2, ?_⟩
    unfold sortDesc3
    by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ c <;> by_cases h3 : a ≥ c <;> by_cases hbc' : c < b <;>
      simp [h1, h2, h3, hbc'] <;> omega
  · -- w = 1: b > a and b > c
    rw [hew, ho0, ho1]
    simp only [roundWinner] at hw
    have hgt : b > a ∧ b > c := by
      split at hw; · simp at hw
      · split at hw; · assumption
        · simp at hw
    refine ⟨hgt.1, hgt.2, ?_⟩
    unfold sortDesc3
    by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ c <;> by_cases h3 : a ≥ c <;> by_cases hac' : c < a <;>
      simp [h1, h2, h3, hac'] <;> omega
  · -- w = 2: c > a and c > b
    rw [hew, ho0, ho1]
    simp only [roundWinner] at hw
    have hgt : c > a ∧ c > b := by
      split at hw; · simp at hw
      · split at hw; · simp at hw
        · rename_i h1 h2; omega
    refine ⟨hgt.1, hgt.2, ?_⟩
    unfold sortDesc3
    by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ c <;> by_cases h3 : a ≥ c <;> by_cases hab' : b < a <;>
      simp [h1, h2, h3, hab'] <;> omega

/-- Soundness of one `checkWinEdge` for the actual winner `w = roundWinner a b c`. -/
theorem checkWinEdge_sound
    {phases : List Vec6 × List Vec6 × List Vec6}
    {chunks : Array (Array CertNode)}
    {nd : CertNode} {w : Nat} {edge : WinEdge}
    {L : Nat → Nat} {M : Nat × Nat × Nat} {f : Nat → State}
    (hmin3 : PhasesMin3 phases = true)
    (hmeta : allNodesMeta chunks = true)
    (hnd_meta : checkNodeMeta nd = true)
    (hwf : checkWellFormed nd = true)
    (hm : MatchesNode L M nd (f 0))
    (hr : PhaseRun phases M nd.phase f)
    (a b c : Nat) (pa pb pc : List Nat)
    (hf0 : f 0 = (a :: pa, b :: pb, c :: pc))
    (hw_eq : roundWinner a b c = w)
    (hedge : checkWinEdge phases chunks nd w edge = true)
    (hih : ∀ cid, cid < nd.id → ∀ ch, getChunked chunks cid = some ch →
             ∀ L' f', MatchesNode L' M ch (f' 0) → PhaseRun phases M ch.phase f' → False) :
    False := by
  have ⟨hvec0, hnd_s, hnd_labs, hlt_labs⟩ := checkWellFormed_sound hwf hm
  rw [hf0] at hnd_s
  have ⟨hab, hac, hbc, ha_pa, hb_pb, hc_pc⟩ := nodup_three_heads hnd_s
  have hstep0 : roundStep (a :: pa, b :: pb, c :: pc) = some (f 1) := by
    rw [← hf0]; exact hr.hstep 0
  have hph_lt3 : nd.phase < 3 := by
    simp only [checkNodeMeta, Bool.and_eq_true, decide_eq_true_eq] at hnd_meta
    exact hnd_meta.1
  have ⟨v1, hv1, hv1_ph⟩ := hr.hvec 1
  have hs1_3 : 3 ≤ (f 1).1.length ∧ 3 ≤ (f 1).2.1.length ∧ 3 ≤ (f 1).2.2.length := by
    have ⟨h1, h2, h3⟩ := phasesMin3_getPhase hmin3 hv1_ph
    rcases hv1 with ⟨e1, e2, e3, _, _, _⟩
    omega
  have hrelaxed : relaxedStep (nd.lens.1, nd.lens.2.1, nd.lens.2.2,
      nd.mxPos.1, nd.mxPos.2.1, nd.mxPos.2.2) w = some v1 := by
    rw [← hw_eq]
    exact roundStep_relaxedStep (hf0 ▸ hvec0) hstep0 hv1
      (fun h => h ▸ ha_pa) (fun h => h ▸ hb_pb) (fun h => h ▸ hc_pc)
      hab hac hbc
      (fun h => hr.hwin0 0 a pa b pb c pc hf0 h)
      (fun h => hr.hwin1 0 a pa b pb c pc hf0 h)
      (fun h => hr.hwin2 0 a pa b pb c pc hf0 h)
      hs1_3
  have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 := by
    rw [← hw_eq]; simp only [roundWinner]
    split; exact Or.inl rfl; split; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  cases edge with
  | phaseOut =>
    simp only [checkWinEdge, hrelaxed, Bool.not_eq_true'] at hedge
    have hmod : (nd.phase + 1) % 3 = (nd.phase + 1) % 3 := rfl
    rw [hedge] at hv1_ph
    simp at hv1_ph
  | maxLoss lp =>
    simp only [checkWinEdge] at hedge
    rcases hpl : nd.piles with ⟨p0, p1, p2⟩
    rw [hpl] at hedge
    cases p0 with
    | nil => simp at hedge
    | cons sl0 r0 =>
      cases sl0 with
      | p _ _ => simp at hedge
      | s e0 =>
        cases p1 with
        | nil => simp at hedge
        | cons sl1 r1 =>
          cases sl1 with
          | p _ _ => simp at hedge
          | s e1 =>
            cases p2 with
            | nil => simp at hedge
            | cons sl2 r2 =>
              cases sl2 with
              | p _ _ => simp at hedge
              | s e2 =>
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hedge
                rcases hedge with ⟨⟨hlp_ne, hlp_lt⟩, hel_eq⟩
                have hp0' := hm.hp0; have hp1' := hm.hp1; have hp2' := hm.hp2
                rw [hpl, hf0] at hp0' hp1' hp2'
                change L e0 :: expandPile L r0 = a :: pa at hp0'
                change L e1 :: expandPile L r1 = b :: pb at hp1'
                change L e2 :: expandPile L r2 = c :: pc at hp2'
                injection hp0' with ha_eq _; injection hp1' with hb_eq _; injection hp2' with hc_eq _
                have hlp_cases : lp = 0 ∨ lp = 1 ∨ lp = 2 := by omega
                rcases hlp_cases with rfl | rfl | rfl
                · simp [getMx] at hel_eq
                  have haM : a = M.1 := by rw [← ha_eq, hel_eq, hm.hmx0]
                  exact hlp_ne (hw_eq.symm.trans (hr.hwin0 0 a pa b pb c pc hf0 haM)).symm
                · simp [getMx] at hel_eq
                  have hbM : b = M.2.1 := by rw [← hb_eq, hel_eq, hm.hmx1]
                  exact hlp_ne (hw_eq.symm.trans (hr.hwin1 0 a pa b pb c pc hf0 hbM)).symm
                · simp [getMx] at hel_eq
                  have hcM : c = M.2.2 := by rw [← hc_eq, hel_eq, hm.hmx2]
                  exact hlp_ne (hw_eq.symm.trans (hr.hwin2 0 a pa b pb c pc hf0 hcM)).symm
  | contra cx cy path =>
    simp only [checkWinEdge] at hedge
    rcases hpl : nd.piles with ⟨p0, p1, p2⟩
    rw [hpl] at hedge
    cases p0 with
    | nil => simp at hedge
    | cons sl0 r0 =>
      cases sl0 with
      | p _ _ => simp at hedge
      | s e0 =>
        cases p1 with
        | nil => simp at hedge
        | cons sl1 r1 =>
          cases sl1 with
          | p _ _ => simp at hedge
          | s e1 =>
            cases p2 with
            | nil => simp at hedge
            | cons sl2 r2 =>
              cases sl2 with
              | p _ _ => simp at hedge
              | s e2 =>
                simp only [Bool.and_eq_true] at hedge
                rcases hedge with ⟨hvalid, hpath⟩
                have hp0' := hm.hp0; have hp1' := hm.hp1; have hp2' := hm.hp2
                rw [hpl, hf0] at hp0' hp1' hp2'
                change L e0 :: expandPile L r0 = a :: pa at hp0'
                change L e1 :: expandPile L r1 = b :: pb at hp1'
                change L e2 :: expandPile L r2 = c :: pc at hp2'
                injection hp0' with ha_eq _; injection hp1' with hb_eq _; injection hp2' with hc_eq _
                have hple : L cy ≤ L cx := by
                  rcases checkPath_sound_or_eq hm.hedges hpath with rfl | hlt
                  · exact Nat.le_refl _
                  · exact Nat.le_of_lt hlt
                let ew := if w == 0 then e0 else if w == 1 then e1 else e2
                let o0 := if w == 0 then e1 else e0
                let o1 := if w == 2 then e1 else e2
                let mxw := getMx nd.mx w
                have hgt_w : L o0 < L ew ∧ L o1 < L ew ∧ (mxw ≠ ew → L ew < L mxw) := by
                  rcases hw_cases with rfl | rfl | rfl
                  · have hspec := sortDesc3_eq_winner hab hac hbc a b c (Or.inl ⟨hw_eq, rfl, rfl, rfl⟩)
                    refine ⟨by simpa [ew, o0, ha_eq, hb_eq] using hspec.1,
                            by simpa [ew, o1, ha_eq, hc_eq] using hspec.2.1, ?_⟩
                    intro hne
                    have hmem : L e0 ∈ (f 0).1 := by rw [hf0, ha_eq]; exact List.mem_cons_self ..
                    have he0_19 : e0 < 19 := hlt_labs e0 (by rw [hpl]; simp [pileLabels])
                    have hmx0_19 : nd.mx.1 < 19 := by
                      simp only [checkWellFormed, hpl, Bool.and_eq_true, beq_iff_eq] at hwf
                      exact hlt_labs nd.mx.1 (by rw [hpl]; simp [findMxPosAux_mem hwf.1.1.1.1.2])
                    have hLne : L e0 ≠ M.1 := fun h => hne (hm.hinj nd.mx.1 e0 hmx0_19 he0_19 (hm.hmx0.trans h.symm))
                    simpa [ew, mxw, getMx, hm.hmx0] using hr.hmax0 0 (L e0) hmem hLne
                  · have hspec := sortDesc3_eq_winner hab hac hbc b a c (Or.inr (Or.inl ⟨hw_eq, rfl, rfl, rfl⟩))
                    refine ⟨by simpa [ew, o0, ha_eq, hb_eq] using hspec.1,
                            by simpa [ew, o1, hb_eq, hc_eq] using hspec.2.1, ?_⟩
                    intro hne
                    have hmem : L e1 ∈ (f 0).2.1 := by rw [hf0, hb_eq]; exact List.mem_cons_self ..
                    have he1_19 : e1 < 19 := hlt_labs e1 (by rw [hpl]; simp [pileLabels])
                    have hmx1_19 : nd.mx.2.1 < 19 := by
                      simp only [checkWellFormed, hpl, Bool.and_eq_true, beq_iff_eq] at hwf
                      exact hlt_labs nd.mx.2.1 (by rw [hpl]; simp [findMxPosAux_mem hwf.1.1.1.2])
                    have hLne : L e1 ≠ M.2.1 := fun h => hne (hm.hinj nd.mx.2.1 e1 hmx1_19 he1_19 (hm.hmx1.trans h.symm))
                    simpa [ew, mxw, getMx, hm.hmx1] using hr.hmax1 0 (L e1) hmem hLne
                  · have hspec := sortDesc3_eq_winner hab hac hbc c a b (Or.inr (Or.inr ⟨hw_eq, rfl, rfl, rfl⟩))
                    refine ⟨by simpa [ew, o0, ha_eq, hc_eq] using hspec.1,
                            by simpa [ew, o1, hb_eq, hc_eq] using hspec.2.1, ?_⟩
                    intro hne
                    have hmem : L e2 ∈ (f 0).2.2 := by rw [hf0, hc_eq]; exact List.mem_cons_self ..
                    have he2_19 : e2 < 19 := hlt_labs e2 (by rw [hpl]; simp [pileLabels])
                    have hmx2_19 : nd.mx.2.2 < 19 := by
                      simp only [checkWellFormed, hpl, Bool.and_eq_true, beq_iff_eq] at hwf
                      exact hlt_labs nd.mx.2.2 (by rw [hpl]; simp [findMxPosAux_mem hwf.1.1.2])
                    have hLne : L e2 ≠ M.2.2 := fun h => hne (hm.hinj nd.mx.2.2 e2 hmx2_19 he2_19 (hm.hmx2.trans h.symm))
                    simpa [ew, mxw, getMx, hm.hmx2] using hr.hmax2 0 (L e2) hmem hLne
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hvalid
                dsimp only [ew, o0, o1, mxw] at hgt_w
                simp only [beq_iff_eq] at hgt_w
                rcases hvalid with ⟨rfl | rfl, rfl⟩ | ⟨⟨hne, rfl | rfl⟩, rfl⟩
                · omega
                · omega
                · have := hgt_w.2.2 hne; omega
                · have := hgt_w.2.2 hne; omega
  | child cid perm pairOrder ordPath paths =>
    simp only [checkWinEdge] at hedge
    rcases hpl : nd.piles with ⟨p0, p1, p2⟩
    rw [hpl] at hedge
    cases p0 with
    | nil => simp at hedge
    | cons sl0 r0 =>
      cases sl0 with
      | p _ _ => simp at hedge
      | s e0 =>
        cases p1 with
        | nil => simp at hedge
        | cons sl1 r1 =>
          cases sl1 with
          | p _ _ => simp at hedge
          | s e1 =>
            cases p2 with
            | nil => simp at hedge
            | cons sl2 r2 =>
              cases sl2 with
              | p _ _ => simp at hedge
              | s e2 =>
                by_cases hcid : cid < nd.id
                · simp only [hcid, ↓reduceIte, hrelaxed] at hedge
                  cases hget : getChunked chunks cid with
                  | none => simp [hget] at hedge
                  | some ch =>
                    simp only [hget, Bool.and_eq_true] at hedge
                    rcases hedge with ⟨htailOk, hiso⟩
                    have hp0' := hm.hp0; have hp1' := hm.hp1; have hp2' := hm.hp2
                    rw [hpl, hf0] at hp0' hp1' hp2'
                    change L e0 :: expandPile L r0 = a :: pa at hp0'
                    change L e1 :: expandPile L r1 = b :: pb at hp1'
                    change L e2 :: expandPile L r2 = c :: pc at hp2'
                    injection hp0' with ha_eq hpa_eq
                    injection hp1' with hb_eq hpb_eq
                    injection hp2' with hc_eq hpc_eq
                    let ew := if w == 0 then e0 else if w == 1 then e1 else e2
                    let o0 := if w == 0 then e1 else e0
                    let o1 := if w == 2 then e1 else e2
                    let mxw := getMx nd.mx w
                    let added :=
                      if mxw != ew then [(ew, o0), (ew, o1), (mxw, o0), (mxw, o1)]
                      else [(ew, o0), (ew, o1)]
                    let extEdges := added ++ nd.coreGt
                    have hgt_w : L o0 < L ew ∧ L o1 < L ew ∧ L o0 ≠ L o1 ∧
                        sortDesc3 a b c = (if L o1 < L o0 then [L ew, L o0, L o1] else [L ew, L o1, L o0]) ∧
                        (mxw ≠ ew → L ew < L mxw) := by
                      rcases hw_cases with rfl | rfl | rfl
                      · have hspec := sortDesc3_eq_winner hab hac hbc a b c (Or.inl ⟨hw_eq, rfl, rfl, rfl⟩)
                        refine ⟨by simpa [ew, o0, ha_eq, hb_eq] using hspec.1,
                                by simpa [ew, o1, ha_eq, hc_eq] using hspec.2.1,
                                by simpa [o0, o1, hb_eq, hc_eq] using hbc,
                                by simpa [ew, o0, o1, ha_eq, hb_eq, hc_eq] using hspec.2.2, ?_⟩
                        intro hne
                        have hmem : L e0 ∈ (f 0).1 := by rw [hf0, ha_eq]; exact List.mem_cons_self ..
                        have he0_19 : e0 < 19 := hlt_labs e0 (by rw [hpl]; simp [pileLabels])
                        have hmx0_19 : nd.mx.1 < 19 := by
                          simp only [checkWellFormed, hpl, Bool.and_eq_true, beq_iff_eq] at hwf
                          exact hlt_labs nd.mx.1 (by rw [hpl]; simp [findMxPosAux_mem hwf.1.1.1.1.2])
                        have hLne : L e0 ≠ M.1 := fun h => hne (hm.hinj nd.mx.1 e0 hmx0_19 he0_19 (hm.hmx0.trans h.symm))
                        simpa [ew, mxw, getMx, hm.hmx0] using hr.hmax0 0 (L e0) hmem hLne
                      · have hspec := sortDesc3_eq_winner hab hac hbc b a c (Or.inr (Or.inl ⟨hw_eq, rfl, rfl, rfl⟩))
                        refine ⟨by simpa [ew, o0, ha_eq, hb_eq] using hspec.1,
                                by simpa [ew, o1, hb_eq, hc_eq] using hspec.2.1,
                                by simpa [o0, o1, ha_eq, hc_eq] using hac,
                                by simpa [ew, o0, o1, ha_eq, hb_eq, hc_eq] using hspec.2.2, ?_⟩
                        intro hne
                        have hmem : L e1 ∈ (f 0).2.1 := by rw [hf0, hb_eq]; exact List.mem_cons_self ..
                        have he1_19 : e1 < 19 := hlt_labs e1 (by rw [hpl]; simp [pileLabels])
                        have hmx1_19 : nd.mx.2.1 < 19 := by
                          simp only [checkWellFormed, hpl, Bool.and_eq_true, beq_iff_eq] at hwf
                          exact hlt_labs nd.mx.2.1 (by rw [hpl]; simp [findMxPosAux_mem hwf.1.1.1.2])
                        have hLne : L e1 ≠ M.2.1 := fun h => hne (hm.hinj nd.mx.2.1 e1 hmx1_19 he1_19 (hm.hmx1.trans h.symm))
                        simpa [ew, mxw, getMx, hm.hmx1] using hr.hmax1 0 (L e1) hmem hLne
                      · have hspec := sortDesc3_eq_winner hab hac hbc c a b (Or.inr (Or.inr ⟨hw_eq, rfl, rfl, rfl⟩))
                        refine ⟨by simpa [ew, o0, ha_eq, hc_eq] using hspec.1,
                                by simpa [ew, o1, hb_eq, hc_eq] using hspec.2.1,
                                by simpa [o0, o1, ha_eq, hb_eq] using hab,
                                by simpa [ew, o0, o1, ha_eq, hb_eq, hc_eq] using hspec.2.2, ?_⟩
                        intro hne
                        have hmem : L e2 ∈ (f 0).2.2 := by rw [hf0, hc_eq]; exact List.mem_cons_self ..
                        have he2_19 : e2 < 19 := hlt_labs e2 (by rw [hpl]; simp [pileLabels])
                        have hmx2_19 : nd.mx.2.2 < 19 := by
                          simp only [checkWellFormed, hpl, Bool.and_eq_true, beq_iff_eq] at hwf
                          exact hlt_labs nd.mx.2.2 (by rw [hpl]; simp [findMxPosAux_mem hwf.1.1.2])
                        have hLne : L e2 ≠ M.2.2 := fun h => hne (hm.hinj nd.mx.2.2 e2 hmx2_19 he2_19 (hm.hmx2.trans h.symm))
                        simpa [ew, mxw, getMx, hm.hmx2] using hr.hmax2 0 (L e2) hmem hLne
                    have hext : SatEdges L extEdges := by
                      intro x y hmem
                      rcases List.mem_append.mp hmem with hadd | hcg
                      · dsimp only [added] at hadd
                        by_cases hne : mxw ≠ ew
                        · have hb : (mxw != ew) = true := bne_iff_ne.mpr hne
                          simp only [hb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
                            Prod.mk.injEq] at hadd
                          have hlt_mx := hgt_w.2.2.2.2 hne
                          rcases hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
                        · have hb : (mxw != ew) = false := by
                            simp only [bne_eq_false_iff_eq]; exact Classical.not_not.mp hne
                          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                            List.not_mem_nil, or_false, Prod.mk.injEq] at hadd
                          rcases hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
                      · exact hm.hedges x y hcg
                    let appended : List Slot :=
                      if pairOrder == 1 then [.s ew, .s o0, .s o1]
                      else if pairOrder == 2 then [.s ew, .s o1, .s o0]
                      else [.s ew, .p o0 o1]
                    have happ_eq : expandPile L appended = sortDesc3 a b c := by
                      rw [hgt_w.2.2.2.1]
                      dsimp only [appended]
                      by_cases hpo1 : pairOrder == 1
                      · simp only [hpo1, ↓reduceIte] at htailOk ⊢
                        have ho_ne : o0 ≠ o1 := fun h => hgt_w.2.2.1 (by rw [h])
                        have hlt01 : L o1 < L o0 := checkPath_sound_of_ne hext htailOk ho_ne
                        simp [expandPile, expandSlot, hlt01]
                      · simp only [hpo1, Bool.false_eq_true, ↓reduceIte] at htailOk ⊢
                        by_cases hpo2 : pairOrder == 2
                        · simp only [hpo2, ↓reduceIte] at htailOk ⊢
                          have ho_ne : o1 ≠ o0 := fun h => hgt_w.2.2.1 (by rw [h])
                          have hlt10 : L o0 < L o1 := checkPath_sound_of_ne hext htailOk ho_ne
                          have hnot : ¬ (L o1 < L o0) := by omega
                          simp [expandPile, expandSlot, hnot]
                        · simp only [hpo2, Bool.false_eq_true, ↓reduceIte] at htailOk ⊢
                          by_cases hlt01 : L o1 < L o0 <;> simp [expandPile, expandSlot, hlt01]
                    let expPiles :=
                      if w == 0 then (r0 ++ appended, r1, r2)
                      else if w == 1 then (r0, r1 ++ appended, r2)
                      else (r0, r1, r2 ++ appended)
                    have hexp_piles :
                        expandPile L expPiles.1 = (f 1).1 ∧
                        expandPile L expPiles.2.1 = (f 1).2.1 ∧
                        expandPile L expPiles.2.2 = (f 1).2.2 := by
                      rcases hw_cases with rfl | rfl | rfl
                      · simp only [roundStep, hw_eq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep0
                        rw [← hstep0]
                        simp [expPiles, expandPile_append, hpa_eq, hpb_eq, hpc_eq, happ_eq]
                      · simp only [roundStep, hw_eq, show (1 == 0) = false from rfl,
                          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep0
                        rw [← hstep0]
                        simp [expPiles, expandPile_append, hpa_eq, hpb_eq, hpc_eq, happ_eq]
                      · simp only [roundStep, hw_eq, show (2 == 0) = false from rfl,
                          show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep0
                        rw [← hstep0]
                        simp [expPiles, expandPile_append, hpa_eq, hpb_eq, hpc_eq, happ_eq]
                    have hnd_labs' : (pileLabels (.s e0 :: r0) ++ pileLabels (.s e1 :: r1) ++ pileLabels (.s e2 :: r2)).Nodup := by
                      rw [hpl] at hnd_labs; exact hnd_labs
                    have ⟨hnd0, hnd1, hnd2⟩ := nodup_split3 hnd_labs'
                    have hne_r0 : ∀ x y, Slot.p x y ∈ r0 → L x ≠ L y := fun x y hm' =>
                      pair_L_ne_of_nodup hm.hinj hnd0 (fun z hz => hlt_labs z (by rw [hpl]; simp [hz])) x y
                        (List.mem_cons_of_mem _ hm')
                    have hne_r1 : ∀ x y, Slot.p x y ∈ r1 → L x ≠ L y := fun x y hm' =>
                      pair_L_ne_of_nodup hm.hinj hnd1 (fun z hz => hlt_labs z (by rw [hpl]; simp [hz])) x y
                        (List.mem_cons_of_mem _ hm')
                    have hne_r2 : ∀ x y, Slot.p x y ∈ r2 → L x ≠ L y := fun x y hm' =>
                      pair_L_ne_of_nodup hm.hinj hnd2 (fun z hz => hlt_labs z (by rw [hpl]; simp [hz])) x y
                        (List.mem_cons_of_mem _ hm')
                    have hne_app : ∀ x y, Slot.p x y ∈ appended → L x ≠ L y := by
                      intro x y hm'
                      dsimp only [appended] at hm'
                      split at hm'
                      · simp at hm'
                      · split at hm'
                        · simp at hm'
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
                          rcases hm' with h1 | h2
                          · cases h1
                          · cases h2; exact hgt_w.2.2.1
                    have hne_exp :
                        (∀ x y, Slot.p x y ∈ expPiles.1 → L x ≠ L y) ∧
                        (∀ x y, Slot.p x y ∈ expPiles.2.1 → L x ≠ L y) ∧
                        (∀ x y, Slot.p x y ∈ expPiles.2.2 → L x ≠ L y) := by
                      rcases hw_cases with rfl | rfl | rfl <;>
                        simp only [expPiles, beq_self_eq_true, show (1 == 0) = false from rfl,
                          show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                          Bool.false_eq_true, ↓reduceIte, List.mem_append]
                      · exact ⟨fun x y h => h.elim (hne_r0 x y) (hne_app x y), hne_r1, hne_r2⟩
                      · exact ⟨hne_r0, fun x y h => h.elim (hne_r1 x y) (hne_app x y), hne_r2⟩
                      · exact ⟨hne_r0, hne_r1, fun x y h => h.elim (hne_r2 x y) (hne_app x y)⟩
                    have ⟨hmatch_ch, hch_ph⟩ := checkIso_sound hiso (getChunked_meta hmeta hget)
                      hm.hinj hext hm.hmx0 hm.hmx1 hm.hmx2
                      hexp_piles.1 hexp_piles.2.1 hexp_piles.2.2
                      hne_exp.1 hne_exp.2.1 hne_exp.2.2
                    have hr_shift : PhaseRun phases M ch.phase (fun t => f (t + 1)) := by
                      rw [hch_ph]; exact hr.shift
                    exact hih cid hcid ch hget (fun x => L (applyPerm perm x)) (fun t => f (t + 1))
                      hmatch_ch hr_shift
                · simp [hcid] at hedge

/-- Main DAG soundness theorem: by strong induction on node ID, no node in a verified
    certificate can be matched by any `PhaseRun`. -/
theorem dag_node_sound
    {phases : List Vec6 × List Vec6 × List Vec6}
    {chunks : Array (Array CertNode)}
    (hmin3 : PhasesMin3 phases = true)
    (hmeta : allNodesMeta chunks = true)
    (n : Nat)
    (hall : ∀ id, id < n → ∃ nd, getChunked chunks id = some nd ∧ checkNode phases chunks id nd = true) :
    ∀ id, id < n → ∀ nd, getChunked chunks id = some nd →
      ∀ L M f, MatchesNode L M nd (f 0) → PhaseRun phases M nd.phase f → False := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
    intro hid nd hget L M f hm hr
    obtain ⟨nd', hget', hchk⟩ := hall id hid
    rw [hget] at hget'
    injection hget' with heq
    subst heq
    have hnd_meta := getChunked_meta hmeta hget
    have hph_lt3 : nd.phase < 3 := by
      simp only [checkNodeMeta, Bool.and_eq_true, decide_eq_true_eq] at hnd_meta
      exact hnd_meta.1
    simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hid_eq, hwf⟩, hrule⟩
    have ⟨hvec0, hnd_s, hnd_labs, hlt_labs⟩ := checkWellFormed_sound hwf hm
    have ⟨hnd0, hnd1, hnd2⟩ := nodup_split3 hnd_labs
    have hne0 : ∀ x y, Slot.p x y ∈ nd.piles.1 → L x ≠ L y :=
      pair_L_ne_of_nodup hm.hinj hnd0 (fun z hz => hlt_labs z (by simp [hz]))
    have hne1 : ∀ x y, Slot.p x y ∈ nd.piles.2.1 → L x ≠ L y :=
      pair_L_ne_of_nodup hm.hinj hnd1 (fun z hz => hlt_labs z (by simp [hz]))
    have hne2 : ∀ x y, Slot.p x y ∈ nd.piles.2.2 → L x ≠ L y :=
      pair_L_ne_of_nodup hm.hinj hnd2 (fun z hz => hlt_labs z (by simp [hz]))
    cases hrl : nd.rule with
    | phaseNode =>
      rw [hrl] at hrule
      simp only [Bool.not_eq_true'] at hrule
      obtain ⟨v0, hv0, hv0_ph⟩ := hr.hvec 0
      have hveq : v0 = (nd.lens.1, nd.lens.2.1, nd.lens.2.2, nd.mxPos.1, nd.mxPos.2.1, nd.mxPos.2.2) :=
        StateHasVec.unique hv0 hvec0
      subst hveq
      have hmod : (nd.phase + 0) % 3 = nd.phase := by omega
      rw [hmod, hrule] at hv0_ph
      simp at hv0_ph
    | knownPair sp hi lo ordPath cid perm paths =>
      rw [hrl] at hrule
      by_cases hcid : cid < id
      · simp only [hcid, ↓reduceIte] at hrule
        cases hgetc : getChunked chunks cid with
        | none => simp [hgetc] at hrule
        | some ch =>
          cases hgp : getPile nd.piles sp with
          | nil => simp [hgetc, hgp] at hrule
          | cons sl rest =>
            cases sl with
            | s _ => simp [hgetc, hgp] at hrule
            | p a b =>
              simp only [hgetc, hgp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrule
              rcases hrule with ⟨⟨hpair, hpath⟩, hiso⟩
              have hab_in : Slot.p a b ∈ nd.piles.1 ∨ Slot.p a b ∈ nd.piles.2.1 ∨ Slot.p a b ∈ nd.piles.2.2 := by
                simp only [getPile] at hgp
                split at hgp
                · exact Or.inl (hgp ▸ List.mem_cons_self ..)
                · split at hgp
                  · exact Or.inr (Or.inl (hgp ▸ List.mem_cons_self ..))
                  · exact Or.inr (Or.inr (hgp ▸ List.mem_cons_self ..))
              have hLab_ne : L a ≠ L b := by
                rcases hab_in with h | h | h
                · exact hne0 a b h
                · exact hne1 a b h
                · exact hne2 a b h
              have hhilo_ne : hi ≠ lo := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact fun h => hLab_ne (by rw [h])
                · exact fun h => hLab_ne (by rw [h])
              have hlt_hilo : L lo < L hi := checkPath_sound_of_ne hm.hedges hpath hhilo_ne
              have hexp_ab : expandSlot L (.p a b) = [L hi, L lo] := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [expandSlot, hlt_hilo]
                · have hnot : ¬ (L hi < L lo) := by omega
                  simp [expandSlot, hnot]
              let expPiles := setPile nd.piles sp (.s hi :: .s lo :: rest)
              have hexp_eq :
                  expandPile L expPiles.1 = (f 0).1 ∧
                  expandPile L expPiles.2.1 = (f 0).2.1 ∧
                  expandPile L expPiles.2.2 = (f 0).2.2 := by
                simp only [getPile] at hgp
                dsimp only [expPiles, setPile]
                split at hgp
                · rename_i hsp0
                  simp only [hsp0, ↓reduceIte]
                  refine ⟨?_, hm.hp1, hm.hp2⟩
                  rw [← hm.hp0, hgp]
                  change [L hi, L lo] ++ expandPile L rest = expandSlot L (.p a b) ++ expandPile L rest
                  rw [hexp_ab]
                · split at hgp
                  · rename_i hsp0 hsp1
                    simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨hm.hp0, ?_, hm.hp2⟩
                    rw [← hm.hp1, hgp]
                    change [L hi, L lo] ++ expandPile L rest = expandSlot L (.p a b) ++ expandPile L rest
                    rw [hexp_ab]
                  · rename_i hsp0 hsp1
                    simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨hm.hp0, hm.hp1, ?_⟩
                    rw [← hm.hp2, hgp]
                    change [L hi, L lo] ++ expandPile L rest = expandSlot L (.p a b) ++ expandPile L rest
                    rw [hexp_ab]
              have hne_exp :
                  (∀ x y, Slot.p x y ∈ expPiles.1 → L x ≠ L y) ∧
                  (∀ x y, Slot.p x y ∈ expPiles.2.1 → L x ≠ L y) ∧
                  (∀ x y, Slot.p x y ∈ expPiles.2.2 → L x ≠ L y) := by
                simp only [getPile] at hgp
                dsimp only [expPiles, setPile]
                split at hgp
                · rename_i hsp0; simp only [hsp0, ↓reduceIte]
                  exact ⟨fun x y h => by
                    simp only [List.mem_cons] at h
                    rcases h with h1 | h2 | h3
                    · cases h1
                    · cases h2
                    · exact hne0 x y (hgp ▸ List.mem_cons_of_mem _ h3), hne1, hne2⟩
                · split at hgp
                  · rename_i hsp0 hsp1; simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hne0, fun x y h => by
                      simp only [List.mem_cons] at h
                      rcases h with h1 | h2 | h3
                      · cases h1
                      · cases h2
                      · exact hne1 x y (hgp ▸ List.mem_cons_of_mem _ h3), hne2⟩
                  · rename_i hsp0 hsp1; simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hne0, hne1, fun x y h => by
                      simp only [List.mem_cons] at h
                      rcases h with h1 | h2 | h3
                      · cases h1
                      · cases h2
                      · exact hne2 x y (hgp ▸ List.mem_cons_of_mem _ h3)⟩
              have ⟨hmatch_ch, hch_ph⟩ := checkIso_sound hiso (getChunked_meta hmeta hgetc)
                hm.hinj hm.hedges hm.hmx0 hm.hmx1 hm.hmx2
                hexp_eq.1 hexp_eq.2.1 hexp_eq.2.2
                hne_exp.1 hne_exp.2.1 hne_exp.2.2
              exact ih cid hcid (by omega) ch hgetc (fun x => L (applyPerm perm x)) M f
                hmatch_ch (hch_ph.symm ▸ hr)
      · simp [hcid] at hrule
    | splitPair sp b1 b2 =>
      rw [hrl] at hrule
      by_cases hcids : b1.child < id ∧ b2.child < id
      · cases hget1 : getChunked chunks b1.child with
        | none => simp [hcids.1, hcids.2, hget1] at hrule
        | some ch1 =>
          cases hget2 : getChunked chunks b2.child with
          | none => simp [hcids.1, hcids.2, hget1, hget2] at hrule
          | some ch2 =>
            cases hgp : getPile nd.piles sp with
            | nil => simp [hcids.1, hcids.2, hget1, hget2, hgp] at hrule
            | cons sl rest =>
              cases sl with
              | s _ => simp [hcids.1, hcids.2, hget1, hget2, hgp] at hrule
              | p a b =>
                simp [hcids.1, hcids.2, hget1, hget2, hgp] at hrule
                rcases hrule with ⟨hpair, hiso1, hiso2⟩
                have hab_in : Slot.p a b ∈ nd.piles.1 ∨ Slot.p a b ∈ nd.piles.2.1 ∨ Slot.p a b ∈ nd.piles.2.2 := by
                  simp only [getPile] at hgp
                  split at hgp
                  · exact Or.inl (hgp ▸ List.mem_cons_self ..)
                  · split at hgp
                    · exact Or.inr (Or.inl (hgp ▸ List.mem_cons_self ..))
                    · exact Or.inr (Or.inr (hgp ▸ List.mem_cons_self ..))
                have hLab_ne : L a ≠ L b := by
                  rcases hab_in with h | h | h
                  · exact hne0 a b h
                  · exact hne1 a b h
                  · exact hne2 a b h
                -- Helper to close either branch `(br, ch)` once we know `L br.lo < L br.hi`
                have hbranch : ∀ (br : PairBranch) (ch : CertNode),
                    br.child < id →
                    getChunked chunks br.child = some ch →
                    ((br.hi = a ∧ br.lo = b) ∨ (br.hi = b ∧ br.lo = a)) →
                    L br.lo < L br.hi →
                    checkIso ch br.perm (setPile nd.piles sp (.s br.hi :: .s br.lo :: rest))
                      nd.mx nd.phase ((br.hi, br.lo) :: nd.coreGt) br.paths = true →
                    False := by
                  intro br ch hlt_id hgetc hbr_ab hlt_L hiso_br
                  have hexp_ab : expandSlot L (.p a b) = [L br.hi, L br.lo] := by
                    rcases hbr_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rw [h1, h2] at hlt_L ⊢; simp [expandSlot, hlt_L]
                    · rw [h1, h2] at hlt_L ⊢; have hnot : ¬ (L b < L a) := by omega
                      simp [expandSlot, hnot]
                  let expPiles := setPile nd.piles sp (.s br.hi :: .s br.lo :: rest)
                  have hexp_eq :
                      expandPile L expPiles.1 = (f 0).1 ∧
                      expandPile L expPiles.2.1 = (f 0).2.1 ∧
                      expandPile L expPiles.2.2 = (f 0).2.2 := by
                    simp only [getPile] at hgp
                    dsimp only [expPiles, setPile]
                    split at hgp
                    · rename_i hsp0; simp only [hsp0, ↓reduceIte]
                      refine ⟨?_, hm.hp1, hm.hp2⟩
                      rw [← hm.hp0, hgp]
                      change [L br.hi, L br.lo] ++ expandPile L rest = expandSlot L (.p a b) ++ expandPile L rest
                      rw [hexp_ab]
                    · split at hgp
                      · rename_i hsp0 hsp1; simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                        refine ⟨hm.hp0, ?_, hm.hp2⟩
                        rw [← hm.hp1, hgp]
                        change [L br.hi, L br.lo] ++ expandPile L rest = expandSlot L (.p a b) ++ expandPile L rest
                        rw [hexp_ab]
                      · rename_i hsp0 hsp1; simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                        refine ⟨hm.hp0, hm.hp1, ?_⟩
                        rw [← hm.hp2, hgp]
                        change [L br.hi, L br.lo] ++ expandPile L rest = expandSlot L (.p a b) ++ expandPile L rest
                        rw [hexp_ab]
                  have hne_exp :
                      (∀ x y, Slot.p x y ∈ expPiles.1 → L x ≠ L y) ∧
                      (∀ x y, Slot.p x y ∈ expPiles.2.1 → L x ≠ L y) ∧
                      (∀ x y, Slot.p x y ∈ expPiles.2.2 → L x ≠ L y) := by
                    simp only [getPile] at hgp
                    dsimp only [expPiles, setPile]
                    split at hgp
                    · rename_i hsp0; simp only [hsp0, ↓reduceIte]
                      exact ⟨fun x y h => by
                        simp only [List.mem_cons] at h
                        rcases h with h1 | h2 | h3
                        · cases h1
                        · cases h2
                        · exact hne0 x y (hgp ▸ List.mem_cons_of_mem _ h3), hne1, hne2⟩
                    · split at hgp
                      · rename_i hsp0 hsp1; simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨hne0, fun x y h => by
                          simp only [List.mem_cons] at h
                          rcases h with h1 | h2 | h3
                          · cases h1
                          · cases h2
                          · exact hne1 x y (hgp ▸ List.mem_cons_of_mem _ h3), hne2⟩
                      · rename_i hsp0 hsp1; simp only [hsp0, hsp1, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨hne0, hne1, fun x y h => by
                          simp only [List.mem_cons] at h
                          rcases h with h1 | h2 | h3
                          · cases h1
                          · cases h2
                          · exact hne2 x y (hgp ▸ List.mem_cons_of_mem _ h3)⟩
                  have hext : SatEdges L ((br.hi, br.lo) :: nd.coreGt) := by
                    intro x y hmem
                    rcases List.mem_cons.mp hmem with heq' | hcg
                    · cases heq'; exact hlt_L
                    · exact hm.hedges x y hcg
                  have ⟨hmatch_ch, hch_ph⟩ := checkIso_sound hiso_br (getChunked_meta hmeta hgetc)
                    hm.hinj hext hm.hmx0 hm.hmx1 hm.hmx2
                    hexp_eq.1 hexp_eq.2.1 hexp_eq.2.2
                    hne_exp.1 hne_exp.2.1 hne_exp.2.2
                  exact ih br.child hlt_id (by omega) ch hgetc (fun x => L (applyPerm br.perm x)) M f
                    hmatch_ch (hch_ph.symm ▸ hr)
                by_cases hlt_ab : L b < L a
                · rcases hpair with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                  · exact hbranch b1 ch1 hcids.1 hget1 (Or.inl ⟨h1, h2⟩) (by rw [h1, h2]; exact hlt_ab) hiso1
                  · exact hbranch b2 ch2 hcids.2 hget2 (Or.inl ⟨h3, h4⟩) (by rw [h3, h4]; exact hlt_ab) hiso2
                · have hlt_ba : L a < L b := by omega
                  rcases hpair with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                  · exact hbranch b2 ch2 hcids.2 hget2 (Or.inr ⟨h3, h4⟩) (by rw [h3, h4]; exact hlt_ba) hiso2
                  · exact hbranch b1 ch1 hcids.1 hget1 (Or.inr ⟨h1, h2⟩) (by rw [h1, h2]; exact hlt_ba) hiso1
      · have hcbool : (decide (b1.child < id) && decide (b2.child < id)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [hcbool] at hrule
    | winners e0 e1 e2 =>
      rw [hrl] at hrule
      simp only [Bool.and_eq_true] at hrule
      rcases hrule with ⟨⟨he0, he1⟩, he2⟩
      have hstep0 := hr.hstep 0
      rcases hf0 : f 0 with ⟨pa0, pb0, pc0⟩
      rw [hf0] at hstep0
      cases pa0 with
      | nil => simp [roundStep] at hstep0
      | cons a pa =>
        cases pb0 with
        | nil => simp [roundStep] at hstep0
        | cons b pb =>
          cases pc0 with
          | nil => simp [roundStep] at hstep0
          | cons c pc =>
            have hih' : ∀ cid, cid < nd.id → ∀ ch, getChunked chunks cid = some ch →
                ∀ L' f', MatchesNode L' M ch (f' 0) → PhaseRun phases M ch.phase f' → False := by
              intro cid hcid ch hgetc L' f' hm' hr'
              exact ih cid (by omega) (by omega) ch hgetc L' M f' hm' hr'
            have hw_cases : roundWinner a b c = 0 ∨ roundWinner a b c = 1 ∨ roundWinner a b c = 2 := by
              simp only [roundWinner]
              split; exact Or.inl rfl; split; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
            rcases hw_cases with hw | hw | hw
            · exact checkWinEdge_sound hmin3 hmeta hnd_meta hwf hm hr a b c pa pb pc hf0 hw he0 hih'
            · exact checkWinEdge_sound hmin3 hmeta hnd_meta hwf hm hr a b c pa pb pc hf0 hw he1 hih'
            · exact checkWinEdge_sound hmin3 hmeta hnd_meta hwf hm hr a b c pa pb pc hf0 hw he2 hih'

/-- Connecting `checkSlice` (verified by `decide`) to universal quantification over node IDs. -/
theorem checkSlice_implies_forall
    {phases : List Vec6 × List Vec6 × List Vec6}
    {chunks : Array (Array CertNode)} {lo hi : Nat}
    (h : checkSlice phases chunks lo hi = true) :
    ∀ id, lo ≤ id → id < hi →
      ∃ nd, getChunked chunks id = some nd ∧ checkNode phases chunks id nd = true := by
  simp only [checkSlice, List.all_eq_true, List.mem_range] at h
  intro id hlo hhi
  have hk := h (id - lo) (by omega)
  have heq : lo + (id - lo) = id := by omega
  rw [heq] at hk
  cases hget : getChunked chunks id with
  | none => simp [hget] at hk
  | some nd => simp [hget] at hk; exact ⟨nd, rfl, hk⟩

/-- Helper: `expandPile L ((List.range n).map (fun k => Slot.s (off + k)))` reads slice `off .. off+n`. -/
theorem expandPile_range_getD (L : Nat → Nat) :
    ∀ (off : Nat) (l : List Nat),
      (∀ k, (hk : k < l.length) → L (off + k) = l[k]) →
      expandPile L ((List.range l.length).map fun k => Slot.s (off + k)) = l := by
  intro off l
  induction l generalizing off with
  | nil => intro _; rfl
  | cons x r ih =>
    intro hget
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    change L (off + 0) :: expandPile L ((List.range r.length).map (fun k => Slot.s (off + (k + 1)))) = x :: r
    have hx : L (off + 0) = x := hget 0 (by simp)
    rw [hx]
    congr 1
    have hfn : (fun k => Slot.s (off + (k + 1))) = (fun k => Slot.s ((off + 1) + k)) := by
      funext k; congr 1; omega
    rw [hfn]
    exact ih (off + 1) (fun k hk => by
      have := hget (k + 1) (by simp; omega)
      have heq : off + 1 + k = off + (k + 1) := by omega
      rw [heq]; simpa using this)

/-- Helper: `concretePos m l = some i` implies `i < l.length` and `l[i] = m`. -/
theorem concretePos_some_getElem {m : Nat} :
    ∀ {l : List Nat} {i : Nat},
      concretePos m l = some i → ∃ (hi : i < l.length), l[i] = m
  | [], _, h => by simp [concretePos] at h
  | x :: r, i, h => by
    simp only [concretePos] at h
    by_cases hxm : x == m
    · simp [hxm] at h; subst h
      exact ⟨by simp, eq_of_beq hxm⟩
    · simp [hxm] at h
      rcases h with ⟨j, hj, rfl⟩
      obtain ⟨hjlt, hjget⟩ := concretePos_some_getElem hj
      exact ⟨by simp; omega, by simpa using hjget⟩

theorem getElem_inj_of_nodup :
    ∀ {l : List Nat}, l.Nodup →
      ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | x :: r, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega : j' < r.length)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < r.length)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        congr 1
        exact getElem_inj_of_nodup hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq

/-- Soundness of `checkRoot`: no `PhaseRun` starting at a state with 19 distinct cards and
    reduced vector `v` can exist if the DAG certificate for `v` passes `checkRoot` and `checkNode`. -/
theorem checkRoot_sound
    {phases : List Vec6 × List Vec6 × List Vec6}
    {chunks : Array (Array CertNode)}
    {v : Vec6} {rootId : Nat} {rootPerm : List Nat} {rootPaths : List (List Nat)}
    (hmin3 : PhasesMin3 phases = true)
    (hmeta : allNodesMeta chunks = true)
    (hsum : v.1 + v.2.1 + v.2.2.1 = 19)
    (hall : ∀ id, id < rootId + 1 → ∃ nd, getChunked chunks id = some nd ∧ checkNode phases chunks id nd = true)
    (hroot : checkRoot chunks v rootId rootPerm rootPaths = true)
    {M f} (hr : PhaseRun phases M 0 f)
    (hdist : ((f 0).1 ++ (f 0).2.1 ++ (f 0).2.2).Nodup)
    (hv : StateHasVec (f 0) M v) : False := by
  rcases v with ⟨s0, s1, s2, i0, i1, i2⟩
  dsimp only at hsum
  simp only [checkRoot] at hroot
  cases hget : getChunked chunks rootId with
  | none => simp [hget] at hroot
  | some nd =>
    simp only [hget] at hroot
    simp only [StateHasVec] at hv
    rcases hv with ⟨hs0, hs1, hs2, hi0, hi1, hi2⟩
    let deck := (f 0).1 ++ (f 0).2.1 ++ (f 0).2.2
    have hdeck_len : deck.length = 19 := by
      simp only [deck, List.length_append, hs0, hs1, hs2, hsum]
    let L : Nat → Nat := fun k => deck.getD k 0
    have hL_inj : Inj19 L := by
      intro a b ha hb heq
      have ha' : a < deck.length := by omega
      have hb' : b < deck.length := by omega
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
        List.getElem?_eq_getElem hb', Option.getD_some] at heq
      exact getElem_inj_of_nodup hdist ha' hb' heq
    have hL0 : ∀ k, (hk : k < (f 0).1.length) → L k = (f 0).1[k] := by
      intro k hk
      have hk1 : k < ((f 0).1 ++ (f 0).2.1).length := by simp; omega
      have hk2 : k < deck.length := by simp [deck]; omega
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some,
        deck, List.getElem_append_left hk1, List.getElem_append_left hk]
    have hL1 : ∀ k, (hk : k < (f 0).2.1.length) → L (s0 + k) = (f 0).2.1[k] := by
      intro k hk
      have hk1 : s0 + k < ((f 0).1 ++ (f 0).2.1).length := by simp; omega
      have hk2 : s0 + k < deck.length := by simp [deck]; omega
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some,
        deck, List.getElem_append_left hk1]
      rw [List.getElem_append_right (by omega : (f 0).1.length ≤ s0 + k)]
      congr 1; omega
    have hL2 : ∀ k, (hk : k < (f 0).2.2.length) → L (s0 + s1 + k) = (f 0).2.2[k] := by
      intro k hk
      have hk2 : s0 + s1 + k < deck.length := by simp [deck]; omega
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some, deck]
      rw [List.getElem_append_right (by simp; omega : ((f 0).1 ++ (f 0).2.1).length ≤ s0 + s1 + k)]
      congr 1; simp; omega
    obtain ⟨hi0_lt, hi0_get⟩ := concretePos_some_getElem hi0
    obtain ⟨hi1_lt, hi1_get⟩ := concretePos_some_getElem hi1
    obtain ⟨hi2_lt, hi2_get⟩ := concretePos_some_getElem hi2
    have hmx0 : L i0 = M.1 := by rw [hL0 i0 hi0_lt, hi0_get]
    have hmx1 : L (s0 + i1) = M.2.1 := by rw [hL1 i1 hi1_lt, hi1_get]
    have hmx2 : L (s0 + s1 + i2) = M.2.2 := by rw [hL2 i2 hi2_lt, hi2_get]
    have hp0 : expandPile L ((List.range s0).map Slot.s) = (f 0).1 := by
      have hfn : (Slot.s : Nat → Slot) = (fun k => Slot.s (0 + k)) := by funext k; simp
      rw [← hs0, hfn]
      exact expandPile_range_getD L 0 (f 0).1 (fun k hk => by simpa using hL0 k hk)
    have hp1 : expandPile L ((List.range s1).map fun k => Slot.s (s0 + k)) = (f 0).2.1 := by
      rw [← hs1]
      exact expandPile_range_getD L s0 (f 0).2.1 (fun k hk => hL1 k hk)
    have hp2 : expandPile L ((List.range s2).map fun k => Slot.s (s0 + s1 + k)) = (f 0).2.2 := by
      rw [← hs2]
      exact expandPile_range_getD L (s0 + s1) (f 0).2.2 (fun k hk => hL2 k hk)
    have hedges : SatEdges L ((((List.range s0).filter (· != i0)).map fun k => (i0, k)) ++
        (((List.range s1).filter (· != i1)).map fun k => (s0 + i1, s0 + k)) ++
        (((List.range s2).filter (· != i2)).map fun k => (s0 + s1 + i2, s0 + s1 + k))) := by
      intro x y hmem
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne,
        Prod.mk.injEq] at hmem
      rcases hmem with (⟨k, ⟨hk, hkne⟩, rfl, rfl⟩ | ⟨k, ⟨hk, hkne⟩, rfl, rfl⟩) | ⟨k, ⟨hk, hkne⟩, rfl, rfl⟩
      · have hLk : L k ∈ (f 0).1 := by rw [hL0 k (by omega)]; exact List.getElem_mem _
        have hLne : L k ≠ M.1 := fun h => hkne (hL_inj k i0 (by omega) (by omega) (h.trans hmx0.symm))
        rw [hmx0]; exact hr.hmax0 0 (L k) hLk hLne
      · have hLk : L (s0 + k) ∈ (f 0).2.1 := by rw [hL1 k (by omega)]; exact List.getElem_mem _
        have hLne : L (s0 + k) ≠ M.2.1 := fun h =>
          hkne (by have := hL_inj (s0 + k) (s0 + i1) (by omega) (by omega) (h.trans hmx1.symm); omega)
        rw [hmx1]; exact hr.hmax1 0 (L (s0 + k)) hLk hLne
      · have hLk : L (s0 + s1 + k) ∈ (f 0).2.2 := by rw [hL2 k (by omega)]; exact List.getElem_mem _
        have hLne : L (s0 + s1 + k) ≠ M.2.2 := fun h =>
          hkne (by have := hL_inj (s0 + s1 + k) (s0 + s1 + i2) (by omega) (by omega) (h.trans hmx2.symm); omega)
        rw [hmx2]; exact hr.hmax2 0 (L (s0 + s1 + k)) hLk hLne
    have hno_pair : ∀ (n off : Nat) (a b : Nat),
        Slot.p a b ∈ ((List.range n).map fun k => Slot.s (off + k)) → L a ≠ L b := by
      intro n off a b h; simp at h
    have hno_pair0 : ∀ a b, Slot.p a b ∈ (List.range s0).map Slot.s → L a ≠ L b := by
      intro a b h; simp at h
    have ⟨hmatch, hph0⟩ := checkIso_sound hroot (getChunked_meta hmeta hget)
      hL_inj hedges hmx0 hmx1 hmx2 hp0 hp1 hp2
      hno_pair0 (hno_pair s1 s0) (hno_pair s2 (s0 + s1))
    exact dag_node_sound hmin3 hmeta (rootId + 1) hall rootId (by omega) nd hget
      (fun x => L (applyPerm rootPerm x)) M f hmatch (hph0.symm ▸ hr)

-- ============================================================================
-- 4C. `swapBC` symmetry, `pruneOnce` / `coreFrom` soundness, and `removePair`
-- ============================================================================

/-- Shifting a phase-0 `PhaseRun` by `3 * k` steps preserves phase 0. -/
theorem PhaseRun.shift3 {phases M f} (hr : PhaseRun phases M 0 f) (k : Nat) :
    PhaseRun phases M 0 (fun t => f (t + 3 * k)) where
  hstep t := by
    have heq : t + 1 + 3 * k = t + 3 * k + 1 := by omega
    rw [heq]; exact hr.hstep (t + 3 * k)
  hvec t := by
    obtain ⟨v, hv, hph⟩ := hr.hvec (t + 3 * k)
    refine ⟨v, hv, ?_⟩
    have hmod : (0 + t) % 3 = (0 + (t + 3 * k)) % 3 := by omega
    rw [hmod]; exact hph
  hmax0 t := hr.hmax0 (t + 3 * k)
  hmax1 t := hr.hmax1 (t + 3 * k)
  hmax2 t := hr.hmax2 (t + 3 * k)
  hwin0 t := hr.hwin0 (t + 3 * k)
  hwin1 t := hr.hwin1 (t + 3 * k)
  hwin2 t := hr.hwin2 (t + 3 * k)

/-- Membership in `foldl` dedup equals membership in original list or accumulator. -/
theorem mem_foldl_dedup (xs : List Vec6) :
    ∀ (acc : List Vec6) (x : Vec6),
      x ∈ xs.foldl (fun a y => if a.contains y then a else y :: a) acc ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs with
  | nil => intro acc x; simp
  | cons y r ih =>
    intro acc x
    simp only [List.foldl_cons, ih]
    by_cases hc : acc.contains y = true
    · simp only [hc, ↓reduceIte, List.mem_cons]
      have hy : y ∈ acc := mem_of_contains_eq_true hc
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h

theorem relaxedStep_min3 {v nv : Vec6} {w : Nat} (h : relaxedStep v w = some nv) :
    Vec6Min3 nv = true := by
  rcases v with ⟨s0, s1, s2, i0, i1, i2⟩
  simp [relaxedStep] at h
  rcases h with ⟨_, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  simp [Vec6Min3]
  omega

theorem phasesOf_min3 {alive : List Vec6} (h : ∀ v ∈ alive, Vec6Min3 v = true) :
    PhasesMin3 (phasesOf alive) = true := by
  simp only [PhasesMin3, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map,
      List.mem_flatMap] at hx
    rcases hx with ⟨⟨u, v1, v2⟩, ⟨u', hu', w0, _, h1⟩, rfl⟩
    split at h1
    · simp at h1
    · simp only [List.mem_flatMap] at h1
      rcases h1 with ⟨w1, _, h2⟩
      split at h2
      · simp at h2
      · simp only [List.mem_flatMap] at h2
        rcases h2 with ⟨w2, _, h3⟩
        split at h3
        · simp at h3
        · split at h3
          · simp only [List.mem_singleton, Prod.mk.injEq] at h3
            exact h u (h3.1 ▸ hu')
          · simp at h3
  · intro x hx
    simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map,
      List.mem_flatMap] at hx
    rcases hx with ⟨⟨u, v1, v2⟩, ⟨u', _, w0, _, h1⟩, rfl⟩
    split at h1
    · simp at h1
    · rename_i v1' hv1'
      simp only [List.mem_flatMap] at h1
      rcases h1 with ⟨w1, _, h2⟩
      split at h2
      · simp at h2
      · simp only [List.mem_flatMap] at h2
        rcases h2 with ⟨w2, _, h3⟩
        split at h3
        · simp at h3
        · split at h3
          · simp only [List.mem_singleton, Prod.mk.injEq] at h3
            exact relaxedStep_min3 (h3.2.1 ▸ hv1')
          · simp at h3
  · intro x hx
    simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map,
      List.mem_flatMap] at hx
    rcases hx with ⟨⟨u, v1, v2⟩, ⟨u', _, w0, _, h1⟩, rfl⟩
    split at h1
    · simp at h1
    · simp only [List.mem_flatMap] at h1
      rcases h1 with ⟨w1, _, h2⟩
      split at h2
      · simp at h2
      · rename_i v2' hv2'
        simp only [List.mem_flatMap] at h2
        rcases h2 with ⟨w2, _, h3⟩
        split at h3
        · simp at h3
        · split at h3
          · simp only [List.mem_singleton, Prod.mk.injEq] at h3
            exact relaxedStep_min3 (h3.2.2 ▸ hv2')
          · simp at h3

theorem phasesOf_phase0_sub {alive : List Vec6} {u : Vec6}
    (h : (phasesOf alive).1.contains u = true) : u ∈ alive := by
  have hm := mem_of_contains_eq_true h
  simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map,
    List.mem_flatMap] at hm
  rcases hm with ⟨⟨u0, v1, v2⟩, ⟨u', hu', w0, _, h1⟩, rfl⟩
  split at h1
  · simp at h1
  · simp only [List.mem_flatMap] at h1
    rcases h1 with ⟨w1, _, h2⟩
    split at h2
    · simp at h2
    · simp only [List.mem_flatMap] at h2
      rcases h2 with ⟨w2, _, h3⟩
      split at h3
      · simp at h3
      · split at h3
        · simp only [List.mem_singleton, Prod.mk.injEq] at h3
          exact h3.1 ▸ hu'
        · simp at h3

theorem phasesOf_mem_of_triple {alive : List Vec6} {u v1 v2 v3 : Vec6} {w0 w1 w2 : Nat}
    (hu : u ∈ alive) (hv3 : v3 ∈ alive)
    (hw0 : w0 < 3) (hw1 : w1 < 3) (hw2 : w2 < 3)
    (h1 : relaxedStep u w0 = some v1)
    (h2 : relaxedStep v1 w1 = some v2)
    (h3 : relaxedStep v2 w2 = some v3) :
    (phasesOf alive).1.contains u = true ∧
    (phasesOf alive).2.1.contains v1 = true ∧
    (phasesOf alive).2.2.contains v2 = true ∧
    v3 ∈ threeStepEdges alive u := by
  have hw_mem : ∀ w, w < 3 → w ∈ ([0, 1, 2] : List Nat) := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hv3c : alive.contains v3 = true := by simp [List.contains_eq_mem, hv3]
  have htr : (u, v1, v2) ∈ alive.flatMap (fun u0 =>
      [0, 1, 2].flatMap fun w0' =>
        match relaxedStep u0 w0' with
        | none => []
        | some v1' =>
          [0, 1, 2].flatMap fun w1' =>
            match relaxedStep v1' w1' with
            | none => []
            | some v2' =>
              [0, 1, 2].flatMap fun w2' =>
                match relaxedStep v2' w2' with
                | none => []
                | some v3' => if alive.contains v3' then [(u0, v1', v2')] else []) := by
    rw [List.mem_flatMap]; refine ⟨u, hu, ?_⟩
    rw [List.mem_flatMap]; refine ⟨w0, hw_mem w0 hw0, ?_⟩
    rw [h1, List.mem_flatMap]; refine ⟨w1, hw_mem w1 hw1, ?_⟩
    rw [h2, List.mem_flatMap]; refine ⟨w2, hw_mem w2 hw2, ?_⟩
    rw [h3]; simp [hv3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.contains_eq_mem, decide_eq_true_eq]
    simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map]
    exact ⟨(u, v1, v2), htr, rfl⟩
  · rw [List.contains_eq_mem, decide_eq_true_eq]
    simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map]
    exact ⟨(u, v1, v2), htr, rfl⟩
  · rw [List.contains_eq_mem, decide_eq_true_eq]
    simp only [phasesOf, mem_foldl_dedup, List.not_mem_nil, false_or, List.mem_map]
    exact ⟨(u, v1, v2), htr, rfl⟩
  · simp only [threeStepEdges]
    rw [List.mem_flatMap]; refine ⟨w0, hw_mem w0 hw0, ?_⟩
    rw [h1, List.mem_flatMap]; refine ⟨w1, hw_mem w1 hw1, ?_⟩
    rw [h2, List.mem_flatMap]; refine ⟨w2, hw_mem w2 hw2, ?_⟩
    rw [h3]; simp [hv3]

/-- Helper: one concrete step of a `PhaseRun` produces a `relaxedStep` transition. -/
theorem phaseRun_step_relaxed {phases M ph0 f} (hr : PhaseRun phases M ph0 f)
    (hmin3 : PhasesMin3 phases = true)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup)
    (t : Nat) {v v' : Vec6}
    (hv : StateHasVec (f t) M v) (hv' : StateHasVec (f (t + 1)) M v') :
    ∃ w, w < 3 ∧ relaxedStep v w = some v' := by
  have hstep := hr.hstep t
  rcases hft : f t with ⟨pa0, pb0, pc0⟩
  rw [hft] at hstep
  cases pa0 with
  | nil => simp [roundStep] at hstep
  | cons a pa =>
    cases pb0 with
    | nil => simp [roundStep] at hstep
    | cons b pb =>
      cases pc0 with
      | nil => simp [roundStep] at hstep
      | cons c pc =>
        have hnd := hdist t; rw [hft] at hnd
        have ⟨hab, hac, hbc, ha_pa, hb_pb, hc_pc⟩ := nodup_three_heads hnd
        obtain ⟨v1, hv1, hv1_ph⟩ := hr.hvec (t + 1)
        have hveq : v1 = v' := StateHasVec.unique hv1 hv'
        subst hveq
        have ⟨h1, h2, h3⟩ := phasesMin3_getPhase hmin3 hv1_ph
        have hs3 : 3 ≤ (f (t + 1)).1.length ∧ 3 ≤ (f (t + 1)).2.1.length ∧ 3 ≤ (f (t + 1)).2.2.length := by
          rcases hv' with ⟨e1, e2, e3, _, _, _⟩; omega
        have hrel := roundStep_relaxedStep (hft ▸ hv) hstep hv'
          (fun h => h ▸ ha_pa) (fun h => h ▸ hb_pb) (fun h => h ▸ hc_pc)
          hab hac hbc
          (fun h => hr.hwin0 t a pa b pb c pc hft h)
          (fun h => hr.hwin1 t a pa b pb c pc hft h)
          (fun h => hr.hwin2 t a pa b pb c pc hft h)
          hs3
        have hwlt : roundWinner a b c < 3 := by
          simp only [roundWinner]; split; omega; split; omega; omega
        exact ⟨roundWinner a b c, hwlt, hrel⟩

/-- If every reference state `f (3 * t)` of a `PhaseRun` lies in `alive'`, then the whole
    trajectory is a `PhaseRun` in `phasesOf alive'`. -/
theorem phaseRun_of_phase0_mem {phases M f} {alive' : List Vec6}
    (hr : PhaseRun phases M 0 f)
    (hmin3 : PhasesMin3 phases = true)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup)
    (hmem0 : ∀ t v, StateHasVec (f (3 * t)) M v → v ∈ alive') :
    PhaseRun (phasesOf alive') M 0 f where
  hstep := hr.hstep
  hvec n := by
    let t := n / 3
    let r := n % 3
    have hn : n = 3 * t + r := by omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    obtain ⟨v0, hv0, _⟩ := hr.hvec (3 * t)
    obtain ⟨v1, hv1, _⟩ := hr.hvec (3 * t + 1)
    obtain ⟨v2, hv2, _⟩ := hr.hvec (3 * t + 2)
    obtain ⟨v3, hv3, _⟩ := hr.hvec (3 * (t + 1))
    have hv3' : StateHasVec (f (3 * t + 2 + 1)) M v3 := by
      have heq : 3 * t + 2 + 1 = 3 * (t + 1) := by omega
      rw [heq]; exact hv3
    obtain ⟨w0, hw0, hrel0⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t) hv0 hv1
    obtain ⟨w1, hw1, hrel1⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t + 1) hv1 hv2
    obtain ⟨w2, hw2, hrel2⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t + 2) hv2 hv3'
    have ⟨hp0, hp1, hp2, _⟩ := phasesOf_mem_of_triple
      (hmem0 t v0 hv0) (hmem0 (t + 1) v3 hv3) hw0 hw1 hw2 hrel0 hrel1 hrel2
    rcases hr_cases with hr0 | hr1 | hr2
    · refine ⟨v0, by rw [hn, hr0]; simpa using hv0, ?_⟩
      have hmod : (0 + n) % 3 = 0 := by omega
      rw [hmod]; simpa [getPhase] using hp0
    · refine ⟨v1, by rw [hn, hr1]; exact hv1, ?_⟩
      have hmod : (0 + n) % 3 = 1 := by omega
      rw [hmod]; simpa [getPhase] using hp1
    · refine ⟨v2, by rw [hn, hr2]; exact hv2, ?_⟩
      have hmod : (0 + n) % 3 = 2 := by omega
      rw [hmod]; simpa [getPhase] using hp2
  hmax0 := hr.hmax0
  hmax1 := hr.hmax1
  hmax2 := hr.hmax2
  hwin0 := hr.hwin0
  hwin1 := hr.hwin1
  hwin2 := hr.hwin2

/-- One `pruneOnce` step preserves existence of a `PhaseRun` (after shifting by 3 rounds). -/
theorem phaseRun_pruneOnce {alive : List Vec6} {M f}
    (hr : PhaseRun (phasesOf alive) M 0 f)
    (halive3 : ∀ v ∈ alive, Vec6Min3 v = true)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup) :
    PhaseRun (phasesOf (pruneOnce alive)) M 0 (fun t => f (t + 3)) := by
  have hmin3 := phasesOf_min3 halive3
  have hr' := hr.shift3 1
  have hdist' : ∀ t, ((f (t + 3)).1 ++ (f (t + 3)).2.1 ++ (f (t + 3)).2.2).Nodup :=
    fun t => hdist (t + 3)
  apply phaseRun_of_phase0_mem hr' hmin3 hdist'
  intro t v hv
  -- `f (3 * t + 3)` has vector `v`
  have heq_t1 : 3 * t + 3 = 3 * (t + 1) := by omega
  have hv_t1 : StateHasVec (f (3 * (t + 1))) M v := heq_t1 ▸ hv
  -- `v ∈ alive`
  obtain ⟨v_orig, hv_orig, hph_orig⟩ := hr.hvec (3 * (t + 1))
  have hveq : v_orig = v := StateHasVec.unique hv_orig hv_t1
  rw [hveq] at hph_orig
  have hmod0 : (0 + 3 * (t + 1)) % 3 = 0 := by omega
  rw [hmod0] at hph_orig
  simp only [getPhase, beq_self_eq_true, ↓reduceIte] at hph_orig
  have hv_alive : v ∈ alive := phasesOf_phase0_sub hph_orig
  -- `hasOut v`: 3 steps forward from `3 * (t + 1)` to `3 * (t + 2)`
  obtain ⟨vn1, hvn1, _⟩ := hr.hvec (3 * (t + 1) + 1)
  obtain ⟨vn2, hvn2, _⟩ := hr.hvec (3 * (t + 1) + 2)
  obtain ⟨vn3, hvn3, hph_n3⟩ := hr.hvec (3 * (t + 2))
  have hmod_n3 : (0 + 3 * (t + 2)) % 3 = 0 := by omega
  rw [hmod_n3] at hph_n3; simp only [getPhase, beq_self_eq_true, ↓reduceIte] at hph_n3
  have hvn3_alive : vn3 ∈ alive := phasesOf_phase0_sub hph_n3
  have hvn3' : StateHasVec (f (3 * (t + 1) + 2 + 1)) M vn3 := by
    have heq : 3 * (t + 1) + 2 + 1 = 3 * (t + 2) := by omega
    rw [heq]; exact hvn3
  obtain ⟨wo0, hwo0, hro0⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * (t + 1)) hv_t1 hvn1
  obtain ⟨wo1, hwo1, hro1⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * (t + 1) + 1) hvn1 hvn2
  obtain ⟨wo2, hwo2, hro2⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * (t + 1) + 2) hvn2 hvn3'
  have hout_mem : vn3 ∈ threeStepEdges alive v :=
    (phasesOf_mem_of_triple hv_alive hvn3_alive hwo0 hwo1 hwo2 hro0 hro1 hro2).2.2.2
  have hout : (!(threeStepEdges alive v).isEmpty) = true := by
    cases h : threeStepEdges alive v with
    | nil => rw [h] at hout_mem; simp at hout_mem
    | cons _ _ => rfl
  -- `hasIn v`: 3 steps forward from `3 * t` to `3 * (t + 1)`
  obtain ⟨vp0, hvp0, hph_p0⟩ := hr.hvec (3 * t)
  have hmod_p0 : (0 + 3 * t) % 3 = 0 := by omega
  rw [hmod_p0] at hph_p0; simp only [getPhase, beq_self_eq_true, ↓reduceIte] at hph_p0
  have hvp0_alive : vp0 ∈ alive := phasesOf_phase0_sub hph_p0
  obtain ⟨vp1, hvp1, _⟩ := hr.hvec (3 * t + 1)
  obtain ⟨vp2, hvp2, _⟩ := hr.hvec (3 * t + 2)
  have hv_t1' : StateHasVec (f (3 * t + 2 + 1)) M v := by
    have heq : 3 * t + 2 + 1 = 3 * (t + 1) := by omega
    rw [heq]; exact hv_t1
  obtain ⟨wi0, hwi0, hri0⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t) hvp0 hvp1
  obtain ⟨wi1, hwi1, hri1⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t + 1) hvp1 hvp2
  obtain ⟨wi2, hwi2, hri2⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t + 2) hvp2 hv_t1'
  have hin_mem : v ∈ threeStepEdges alive vp0 :=
    (phasesOf_mem_of_triple hvp0_alive hv_alive hwi0 hwi1 hwi2 hri0 hri1 hri2).2.2.2
  have hin : (alive.flatMap (threeStepEdges alive)).contains v = true := by
    rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_flatMap]
    exact ⟨vp0, hvp0_alive, hin_mem⟩
  simp only [pruneOnce, List.mem_filter, Bool.and_eq_true]
  exact ⟨hv_alive, hout, hin⟩

/-- Iterated `coreFromFuel` preserves existence of a `PhaseRun` (up to a shift by `3 * k`). -/
theorem phaseRun_coreFromFuel :
    ∀ (fuel : Nat) (alive : List Vec6) {M f},
      PhaseRun (phasesOf alive) M 0 f →
      (∀ v ∈ alive, Vec6Min3 v = true) →
      (∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup) →
      ∃ k, PhaseRun (phasesOf (coreFromFuel fuel alive)) M 0 (fun t => f (t + 3 * k))
  | 0, alive, M, f, hr, _, _ => ⟨0, by simpa [coreFromFuel] using hr⟩
  | fuel + 1, alive, M, f, hr, halive3, hdist => by
    simp only [coreFromFuel]
    by_cases hlen : ((pruneOnce alive).length == alive.length) = true
    · simp only [hlen, ↓reduceIte]
      exact ⟨0, by simpa using hr⟩
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
      have hr1 := phaseRun_pruneOnce hr halive3 hdist
      have halive3' : ∀ v ∈ pruneOnce alive, Vec6Min3 v = true := by
        intro v hv; simp only [pruneOnce, List.mem_filter] at hv; exact halive3 v hv.1
      have hdist1 : ∀ t, ((f (t + 3)).1 ++ (f (t + 3)).2.1 ++ (f (t + 3)).2.2).Nodup :=
        fun t => hdist (t + 3)
      obtain ⟨k, hrk⟩ := phaseRun_coreFromFuel fuel (pruneOnce alive) hr1 halive3' hdist1
      refine ⟨k + 1, ?_⟩
      have hfn : (fun t => f (t + 3 * k + 3)) = (fun t => f (t + 3 * (k + 1))) := by
        funext t
        have : t + 3 * k + 3 = t + 3 * (k + 1) := by omega
        rw [this]
      exact hfn ▸ hrk

/-- `relaxedStep` commutes with `swapBC` (swapping winners 1 and 2). -/
theorem relaxedStep_swapBC {u u' : Vec6} {w : Nat} (hw : w < 3)
    (h : relaxedStep u w = some u') :
    ∃ w', w' < 3 ∧ relaxedStep (BatailleN19Dag.swapBC u) w' = some (BatailleN19Dag.swapBC u') := by
  rcases u with ⟨s0, s1, s2, i0, i1, i2⟩
  have hw_c : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hw_c with rfl | rfl | rfl
  · refine ⟨0, by omega, ?_⟩
    simp [relaxedStep, BatailleN19Dag.swapBC] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
    exact ⟨⟨h2, h1⟩, ⟨⟨h3, h5⟩, h4⟩, by simp⟩
  · refine ⟨2, by omega, ?_⟩
    simp [relaxedStep, BatailleN19Dag.swapBC] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, ⟨⟨h3, h5⟩, h4⟩, by simp⟩
  · refine ⟨1, by omega, ?_⟩
    simp [relaxedStep, BatailleN19Dag.swapBC] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, ⟨⟨h3, h5⟩, h4⟩, by simp⟩

/-- Swapping players B and C maps a `PhaseRun` in a `swapBC`-invariant `alive` set
    to a `PhaseRun` in the same `alive` set with swapped permanent maxima `(M.1, M.2.2, M.2.1)`. -/
theorem PhaseRun.swapBC {alive : List Vec6} {M f}
    (hr : PhaseRun (phasesOf alive) M 0 f)
    (halive3 : ∀ v ∈ alive, Vec6Min3 v = true)
    (hsym : ∀ v ∈ alive, BatailleN19Dag.swapBC v ∈ alive)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup) :
    PhaseRun (phasesOf alive) (M.1, M.2.2, M.2.1) 0 (fun t => swapBCState (f t)) := by
  have hmin3 := phasesOf_min3 halive3
  have hstep_sw : ∀ t, roundStep (swapBCState (f t)) = some (swapBCState (f (t + 1))) := by
    intro t
    have hstep := hr.hstep t
    rcases hft : f t with ⟨pa0, pb0, pc0⟩
    rw [hft] at hstep
    cases pa0 with
    | nil => simp [roundStep] at hstep
    | cons a pa =>
      cases pb0 with
      | nil => simp [roundStep] at hstep
      | cons b pb =>
        cases pc0 with
        | nil => simp [roundStep] at hstep
        | cons c pc =>
          have hnd := hdist t; rw [hft] at hnd
          have ⟨hab, hac, hbc, _, _, _⟩ := nodup_three_heads hnd
          rw [roundStep_swapBC a b c pa pb pc hab hac hbc, hstep]
          rfl
  have hvec_sw : ∀ t v, StateHasVec (f t) M v →
      StateHasVec (swapBCState (f t)) (M.1, M.2.2, M.2.1) (BatailleN19Dag.swapBC v) := by
    intro t ⟨s0, s1, s2, i0, i1, i2⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h3, h2, h4, h6, h5⟩
  have hwin_swap : ∀ (a b c : Nat), a ≠ b → a ≠ c → b ≠ c →
      (roundWinner a c b = 0 ↔ roundWinner a b c = 0) ∧
      (roundWinner a c b = 1 ↔ roundWinner a b c = 2) ∧
      (roundWinner a c b = 2 ↔ roundWinner a b c = 1) := by
    intro a b c hab hac hbc
    simp only [roundWinner]
    by_cases h1 : a > b ∧ a > c <;> by_cases h2 : b > a ∧ b > c <;>
      by_cases h3 : a > c ∧ a > b <;> by_cases h4 : c > a ∧ c > b <;>
      simp [h1, h2, h3, h4] <;> omega
  refine ⟨hstep_sw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    let t := n / 3
    let r := n % 3
    have hn : n = 3 * t + r := by omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    obtain ⟨v0, hv0, hph0⟩ := hr.hvec (3 * t)
    obtain ⟨v1, hv1, _⟩ := hr.hvec (3 * t + 1)
    obtain ⟨v2, hv2, _⟩ := hr.hvec (3 * t + 2)
    obtain ⟨v3, hv3, hph3⟩ := hr.hvec (3 * (t + 1))
    have hmod0 : (0 + 3 * t) % 3 = 0 := by omega
    have hmod3 : (0 + 3 * (t + 1)) % 3 = 0 := by omega
    rw [hmod0] at hph0; simp only [getPhase, beq_self_eq_true, ↓reduceIte] at hph0
    rw [hmod3] at hph3; simp only [getPhase, beq_self_eq_true, ↓reduceIte] at hph3
    have hv0_sw : BatailleN19Dag.swapBC v0 ∈ alive := hsym v0 (phasesOf_phase0_sub hph0)
    have hv3_sw : BatailleN19Dag.swapBC v3 ∈ alive := hsym v3 (phasesOf_phase0_sub hph3)
    have hv3' : StateHasVec (f (3 * t + 2 + 1)) M v3 := by
      have heq : 3 * t + 2 + 1 = 3 * (t + 1) := by omega
      rw [heq]; exact hv3
    obtain ⟨w0, hw0, hrel0⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t) hv0 hv1
    obtain ⟨w1, hw1, hrel1⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t + 1) hv1 hv2
    obtain ⟨w2, hw2, hrel2⟩ := phaseRun_step_relaxed hr hmin3 hdist (3 * t + 2) hv2 hv3'
    obtain ⟨w0', hw0', hrel0'⟩ := relaxedStep_swapBC hw0 hrel0
    obtain ⟨w1', hw1', hrel1'⟩ := relaxedStep_swapBC hw1 hrel1
    obtain ⟨w2', hw2', hrel2'⟩ := relaxedStep_swapBC hw2 hrel2
    have ⟨hp0, hp1, hp2, _⟩ := phasesOf_mem_of_triple
      hv0_sw hv3_sw hw0' hw1' hw2' hrel0' hrel1' hrel2'
    rcases hr_cases with hr0 | hr1 | hr2
    · refine ⟨BatailleN19Dag.swapBC v0, by rw [hn, hr0]; simpa using hvec_sw (3 * t) v0 hv0, ?_⟩
      have hmod : (0 + n) % 3 = 0 := by omega
      rw [hmod]; simpa [getPhase] using hp0
    · refine ⟨BatailleN19Dag.swapBC v1, by rw [hn, hr1]; exact hvec_sw (3 * t + 1) v1 hv1, ?_⟩
      have hmod : (0 + n) % 3 = 1 := by omega
      rw [hmod]; simpa [getPhase] using hp1
    · refine ⟨BatailleN19Dag.swapBC v2, by rw [hn, hr2]; exact hvec_sw (3 * t + 2) v2 hv2, ?_⟩
      have hmod : (0 + n) % 3 = 2 := by omega
      rw [hmod]; simpa [getPhase] using hp2
  · intro t; exact hr.hmax0 t
  · intro t; exact hr.hmax2 t
  · intro t; exact hr.hmax1 t
  · intro t a pa b pb c pc hft ha
    have hft' : f t = (a :: pa, c :: pc, b :: pb) := by
      rcases h0 : f t with ⟨x, y, z⟩; simp [swapBCState, h0] at hft; rcases hft with ⟨rfl, rfl, rfl⟩; rfl
    have hnd := hdist t; rw [hft'] at hnd
    have ⟨hac, hab, hcb, _, _, _⟩ := nodup_three_heads hnd
    exact (hwin_swap a c b hac hab hcb).1.mpr (hr.hwin0 t a pa c pc b pb hft' ha)
  · intro t a pa b pb c pc hft hb
    have hft' : f t = (a :: pa, c :: pc, b :: pb) := by
      rcases h0 : f t with ⟨x, y, z⟩; simp [swapBCState, h0] at hft; rcases hft with ⟨rfl, rfl, rfl⟩; rfl
    have hnd := hdist t; rw [hft'] at hnd
    have ⟨hac, hab, hcb, _, _, _⟩ := nodup_three_heads hnd
    exact (hwin_swap a c b hac hab hcb).2.1.mpr (hr.hwin2 t a pa c pc b pb hft' hb)
  · intro t a pa b pb c pc hft hc
    have hft' : f t = (a :: pa, c :: pc, b :: pb) := by
      rcases h0 : f t with ⟨x, y, z⟩; simp [swapBCState, h0] at hft; rcases hft with ⟨rfl, rfl, rfl⟩; rfl
    have hnd := hdist t; rw [hft'] at hnd
    have ⟨hac, hab, hcb, _, _, _⟩ := nodup_three_heads hnd
    exact (hwin_swap a c b hac hab hcb).2.2.mpr (hr.hwin1 t a pa c pc b pb hft' hc)

/-- One complete elimination step (`removePair alive v`): if the DAG certificate refutes `v`
    in `phasesOf alive` (and `alive` is `swapBC`-invariant), then any `PhaseRun` in `phasesOf alive`
    can be shifted to a `PhaseRun` in `phasesOf (removePair alive v)`. -/
theorem phaseRun_removePair
    {alive : List Vec6} {chunks : Array (Array CertNode)}
    {v : Vec6} {rootId : Nat} {rootPerm : List Nat} {rootPaths : List (List Nat)}
    (halive3 : ∀ u ∈ alive, Vec6Min3 u = true)
    (hsym : ∀ u ∈ alive, BatailleN19Dag.swapBC u ∈ alive)
    (hmeta : allNodesMeta chunks = true)
    (hsum : v.1 + v.2.1 + v.2.2.1 = 19)
    (hall : ∀ id, id < rootId + 1 → ∃ nd, getChunked chunks id = some nd ∧
              checkNode (phasesOf alive) chunks id nd = true)
    (hroot : checkRoot chunks v rootId rootPerm rootPaths = true)
    {M f} (hr : PhaseRun (phasesOf alive) M 0 f)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup) :
    ∃ k, PhaseRun (phasesOf (removePair alive v)) M 0 (fun t => f (t + 3 * k)) := by
  have hmin3 := phasesOf_min3 halive3
  let alive' := alive.filter fun x => x != v && x != BatailleN19Dag.swapBC v
  have hmem' : ∀ t u, StateHasVec (f (3 * t)) M u → u ∈ alive' := by
    intro t u hu
    obtain ⟨u0, hu0, hph0⟩ := hr.hvec (3 * t)
    have heq : u0 = u := StateHasVec.unique hu0 hu
    rw [heq] at hph0
    have hmod0 : (0 + 3 * t) % 3 = 0 := by omega
    rw [hmod0] at hph0; simp only [getPhase, beq_self_eq_true, ↓reduceIte] at hph0
    have hu_alive : u ∈ alive := phasesOf_phase0_sub hph0
    have hu_ne_v : u ≠ v := by
      intro hveq; subst hveq
      have hrt := hr.shift3 t
      have hdist_t : ((f (0 + 3 * t)).1 ++ (f (0 + 3 * t)).2.1 ++ (f (0 + 3 * t)).2.2).Nodup := hdist (0 + 3 * t)
      have hv_t : StateHasVec (f (0 + 3 * t)) M u := by simpa using hu
      exact checkRoot_sound hmin3 hmeta hsum hall hroot hrt hdist_t hv_t
    have hu_ne_sw : u ≠ BatailleN19Dag.swapBC v := by
      intro hveq; subst hveq
      have hr_sw := (hr.swapBC halive3 hsym hdist).shift3 t
      have hdist_sw : ((swapBCState (f (0 + 3 * t))).1 ++ (swapBCState (f (0 + 3 * t))).2.1 ++
                       (swapBCState (f (0 + 3 * t))).2.2).Nodup := by
        have hnd := hdist (0 + 3 * t)
        simp only [swapBCState, List.nodup_append] at hnd ⊢
        rcases hnd with ⟨⟨h0, h1, h01⟩, h2, h012⟩
        refine ⟨⟨h0, h2, fun x hx y hy => h012 x (List.mem_append_left _ hx) y hy⟩, h1, ?_⟩
        intro x hx y hy
        rcases List.mem_append.mp hx with hx0 | hx2
        · exact h01 x hx0 y hy
        · exact fun heq => h012 y (List.mem_append_right _ hy) x hx2 heq.symm
      have hv_sw : StateHasVec (swapBCState (f (0 + 3 * t))) (M.1, M.2.2, M.2.1) v := by
        rcases v with ⟨s0, s1, s2, i0, i1, i2⟩
        have hu' : StateHasVec (f (0 + 3 * t)) M (s0, s2, s1, i0, i2, i1) := by
          simpa [BatailleN19Dag.swapBC] using hu
        rcases hu' with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h3, h2, h4, h6, h5⟩
      exact checkRoot_sound hmin3 hmeta hsum hall hroot hr_sw hdist_sw hv_sw
    simp only [alive', List.mem_filter, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hu_alive, hu_ne_v, hu_ne_sw⟩
  have hr' : PhaseRun (phasesOf alive') M 0 f := phaseRun_of_phase0_mem hr hmin3 hdist hmem'
  have halive3' : ∀ u ∈ alive', Vec6Min3 u = true := by
    intro u hu; simp only [alive', List.mem_filter] at hu; exact halive3 u hu.1
  exact phaseRun_coreFromFuel alive'.length alive' hr' halive3' hdist

end BatailleN19Dag
