module

public import BatailleN19Dag
public import BatailleN19Dag.Game

@[expose] public section

/-!
# Analytic Bridge: From Pure Game Rules (`ThreePlayerWar`) to `no_phaseRun_K19`

Pure-core Lean 4 (`v4.33.1`, no Mathlib, zero `sorry`, zero `native_decide`, zero `ofReduceBool`).
Proves:
- `no_infinite_game_19`: no initial partition of 19 cards admits an all-active infinite game.
- `no_infinite_game_non_mult3_lt_20`: no initial partition of `n < 20` cards with `3 ∤ n` admits
  an all-active infinite game (covering `n ∈ {1..11, 13, 14, 16, 17, 19}`).
- `no_infinite_round_robin_lt_20`: no round-robin deal of `n < 20` cards admits an all-active
  infinite game. Together with `witness20_infinite`, this establishes `N_min = 20`.
-/

namespace ThreePlayerWar

/-! ### Part 1: Depth, tail rigidity, distinct depths, and mod-3 pile-size rotation -/

theorem idxOf_add_tailAfter {M : Nat} :
    ∀ {l : List Nat}, M ∈ l → idxOf M l + 1 + tailAfter M l = l.length
  | [], h => by cases h
  | x :: xs, h => by
    simp only [idxOf, tailAfter, List.length_cons]
    by_cases hxm : x = M
    · simp [hxm]; omega
    · simp only [hxm, ↓reduceIte]
      have hxs : M ∈ xs := by cases h with | head => contradiction | tail _ h' => exact h'
      have ih := idxOf_add_tailAfter hxs
      omega

theorem idxOf_eq_concretePos {M : Nat} :
    ∀ {l : List Nat}, M ∈ l → BatailleN19Dag.concretePos M l = some (idxOf M l)
  | [], h => by cases h
  | x :: xs, h => by
    simp only [BatailleN19Dag.concretePos, idxOf]
    by_cases hxm : x = M
    · subst hxm; simp
    · have hbeq : (x == M) = false := beq_false_of_ne hxm
      simp only [hbeq, Bool.false_eq_true, hxm, ↓reduceIte]
      have hxs : M ∈ xs := by cases h with | head => contradiction | tail _ h' => exact h'
      rw [idxOf_eq_concretePos hxs]
      simp [Nat.add_comm]

theorem head_eq_of_idxOf_zero {M : Nat} :
    ∀ {l : List Nat}, M ∈ l → idxOf M l = 0 → l.head? = some M
  | [], h, _ => by cases h
  | x :: xs, _, hi => by
    simp only [idxOf] at hi
    by_cases hxm : x = M
    · subst hxm; rfl
    · simp [hxm] at hi

theorem distinct_depths_on_cycle {n : Nat} {cyc : Nat → State} {M : Player → Nat}
    (hdeck : ∀ k, IsPartitionOfDeck n (cyc k))
    (hstep : ∀ k, step (cyc k) = some (cyc (k + 1)))
    (hM : ∀ p k, M p ∈ pileOf p (cyc k)) :
    ∀ d k (p q : Player), p ≠ q →
      idxOf (M p) (pileOf p (cyc k)) = d →
      idxOf (M q) (pileOf q (cyc k)) ≠ d := by
  intro d
  induction d with
  | zero =>
    intro k p q hpq hp hq
    exact no_two_max_on_top (hdeck k) (hstep k) hpq
      (head_eq_of_idxOf_zero (hM p k) hp)
      (head_eq_of_idxOf_zero (hM q k) hq)
      (hM p (k + 1)) (hM q (k + 1))
  | succ d ih =>
    intro k p q hpq hp hq
    have hp_head : (pileOf p (cyc k)).head? ≠ some (M p) := by
      intro hh
      cases hpl : pileOf p (cyc k) with
      | nil => rw [hpl] at hh; simp at hh
      | cons x xs =>
        rw [hpl] at hh hp
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh; simp [idxOf] at hp
    have hq_head : (pileOf q (cyc k)).head? ≠ some (M q) := by
      intro hh
      cases hpl : pileOf q (cyc k) with
      | nil => rw [hpl] at hh; simp at hh
      | cons x xs =>
        rw [hpl] at hh hq
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh; simp [idxOf] at hq
    have hp1 : idxOf (M p) (pileOf p (cyc (k + 1))) = d := by
      rcases tailAfter_step_of_mem (hdeck k) (hstep k) (hM p k) (hM p (k + 1)) with ⟨hh, _⟩ | ⟨_, hidx, _⟩
      · exact absurd hh hp_head
      · omega
    have hq1 : idxOf (M q) (pileOf q (cyc (k + 1))) = d := by
      rcases tailAfter_step_of_mem (hdeck k) (hstep k) (hM q k) (hM q (k + 1)) with ⟨hh, _⟩ | ⟨_, hidx, _⟩
      · exact absurd hh hq_head
      · omega
    exact ih (k + 1) p q hpq hp1 hq1

theorem step_sizes_mod3 {s s' : State} (hstep : step s = some s') :
    (s'.pA.length + 1) % 3 = s.pA.length % 3 ∧
    (s'.pB.length + 1) % 3 = s.pB.length % 3 ∧
    (s'.pC.length + 1) % 3 = s.pC.length % 3 := by
  cases s with
  | mk pA pB pC =>
    cases pA with
    | nil => simp [step] at hstep
    | cons a ra =>
      cases pB with
      | nil => simp [step] at hstep
      | cons b rb =>
        cases pC with
        | nil => simp [step] at hstep
        | cons c rc =>
          simp only [step] at hstep
          by_cases hA : a ≥ b ∧ a ≥ c
          · simp only [hA, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            simp [sort3Desc_len]; omega
          · simp only [hA, ↓reduceIte] at hstep
            by_cases hB : b ≥ a ∧ b ≥ c
            · simp only [hB, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp [sort3Desc_len]; omega
            · simp only [hB, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp [sort3Desc_len]; omega

theorem stepN_preserves_equal_mod3 {k : Nat} {s s' : State}
    (hstep : stepN k s = some s')
    (heqAB : s.pA.length % 3 = s.pB.length % 3)
    (heqBC : s.pB.length % 3 = s.pC.length % 3) :
    s'.pA.length % 3 = s'.pB.length % 3 ∧ s'.pB.length % 3 = s'.pC.length % 3 := by
  induction k generalizing s with
  | zero => cases hstep; exact ⟨heqAB, heqBC⟩
  | succ k ih =>
    simp only [stepN] at hstep
    cases h1 : step s with
    | none => rw [h1] at hstep; contradiction
    | some s1 =>
      rw [h1] at hstep
      have ⟨mA, mB, mC⟩ := step_sizes_mod3 h1
      exact ih hstep (by omega) (by omega)

theorem dealAux_lengths :
    ∀ (cards : List Nat) (i : Nat) (a b c : List Nat),
      let st := dealAux cards i a b c
      st.pA.length + st.pB.length + st.pC.length = cards.length + a.length + b.length + c.length ∧
      (i % 3 = 0 →
        st.pA.length = a.length + (cards.length + 2) / 3 ∧
        st.pB.length = b.length + (cards.length + 1) / 3 ∧
        st.pC.length = c.length + cards.length / 3) ∧
      (i % 3 = 1 →
        st.pA.length = a.length + cards.length / 3 ∧
        st.pB.length = b.length + (cards.length + 2) / 3 ∧
        st.pC.length = c.length + (cards.length + 1) / 3) ∧
      (i % 3 = 2 →
        st.pA.length = a.length + (cards.length + 1) / 3 ∧
        st.pB.length = b.length + cards.length / 3 ∧
        st.pC.length = c.length + (cards.length + 2) / 3) := by
  intro cards
  induction cards with
  | nil =>
    intro i a b c
    simp [dealAux]
  | cons x xs ih =>
    intro i a b c
    simp only [dealAux, List.length_cons]
    have hcases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hcases with hi | hi | hi
    · simp only [hi]
      have hrec := ih (i + 1) (x :: a) b c
      have h1 : (i + 1) % 3 = 1 := by omega
      have hr := hrec.2.2.1 h1
      simp only [List.length_cons] at hrec hr
      refine ⟨by omega, fun _ => ⟨by omega, by omega, by omega⟩, fun h => by omega, fun h => by omega⟩
    · simp only [hi]
      have hrec := ih (i + 1) a (x :: b) c
      have h2 : (i + 1) % 3 = 2 := by omega
      have hr := hrec.2.2.2 h2
      simp only [List.length_cons] at hrec hr
      refine ⟨by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, fun h => by omega⟩
    · simp only [hi]
      have hrec := ih (i + 1) a b (x :: c)
      have h0 : (i + 1) % 3 = 0 := by omega
      have hr := hrec.2.1 h0
      simp only [List.length_cons] at hrec hr
      refine ⟨by omega, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩⟩

/-- Helper: `dealAux` produces a permutation of `cards ++ a ++ b ++ c`. -/
theorem dealAux_perm :
    ∀ (cards : List Nat) (i : Nat) (a b c : List Nat),
      let st := dealAux cards i a b c
      (st.pA ++ st.pB ++ st.pC).Perm (cards ++ a ++ b ++ c) := by
  intro cards
  induction cards with
  | nil =>
    intro i a b c
    simp only [dealAux, List.nil_append]
    exact ((List.reverse_perm a).append (List.reverse_perm b)).append (List.reverse_perm c)
  | cons x xs ih =>
    intro i a b c
    simp only [dealAux]
    split
    · refine (ih (i + 1) (x :: a) b c).trans ?_
      have h1 : (xs ++ x :: a).Perm (x :: (xs ++ a)) := List.perm_middle
      exact (h1.append_right b).append_right c
    · refine (ih (i + 1) a (x :: b) c).trans ?_
      have h1 : (xs ++ a ++ x :: b).Perm (x :: (xs ++ a ++ b)) := List.perm_middle
      exact h1.append_right c
    · refine (ih (i + 1) a b (x :: c)).trans ?_
      exact List.perm_middle

theorem deal_isPartitionOfDeck {n : Nat} {cards : List Nat} (hd : IsDeck n cards) :
    IsPartitionOfDeck n (deal cards) := by
  have hperm : ((deal cards).pA ++ (deal cards).pB ++ (deal cards).pC).Perm cards := by
    simpa [deal] using dealAux_perm cards 0 [] [] []
  refine ⟨hperm.length_eq.trans hd.1, hperm.nodup_iff.mpr hd.2.1, fun c hc => hd.2.2 c (hperm.mem_iff.mp hc)⟩

/-- No round-robin deal of `n < 24` cards with `3 ∣ n` admits an all-active infinite game. -/
theorem no_infinite_round_robin_mult3_lt_24 {n : Nat} (h3 : n % 3 = 0) (hlt : n < 24)
    {cards : List Nat} (hd : IsDeck n cards) : ¬ ActiveForever (deal cards) := by
  intro hact
  have hpart : IsPartitionOfDeck n (deal cards) := deal_isPartitionOfDeck hd
  have hdl := (dealAux_lengths cards 0 [] [] []).2.1 rfl
  have heq0 : (deal cards).pA.length % 3 = (deal cards).pB.length % 3 ∧
              (deal cards).pB.length % 3 = (deal cards).pC.length % 3 := by
    have hcl : cards.length % 3 = 0 := by rw [hd.1]; exact h3
    simp only [deal, List.length_nil, Nat.zero_add] at hdl ⊢
    omega
  -- Extract a cycle from `deal cards` and preserve equal mod-3 pile lengths into the cycle
  let st : Nat → State := fun k => (hact k).choose
  have hst : ∀ k, stepN k (deal cards) = some (st k) := fun k => (hact k).choose_spec.1
  have hst_deck : ∀ k, IsPartitionOfDeck n (st k) := fun k => stepN_preserves_deck hpart (hst k)
  obtain ⟨a, b, hab, heq⟩ :=
    pigeonhole_nat ((n + 2) ^ (n + 2)) (fun k => encState n (st k)) (fun k => encState_lt (hst_deck k))
  have hst_eq : st a = st b := encState_inj (hst_deck a) (hst_deck b) heq
  let s0 := st a
  let per := b - a
  have hper : 0 < per := by omega
  have hs0_deck : IsPartitionOfDeck n s0 := hst_deck a
  have hs0_cyc : stepN per s0 = some s0 := by
    have hba : a + per = b := by omega
    have h1 := hst b
    rw [← hba, stepN_add, hst a] at h1
    simp only [Option.bind] at h1
    rw [hba, ← hst_eq] at h1
    exact h1
  have hs0_act : ∀ k, ∃ sk, stepN k s0 = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ [] := by
    intro k
    obtain ⟨sk, hsk, ha', hb', hc'⟩ := hact (a + k)
    rw [stepN_add, hst a] at hsk; simp only [Option.bind] at hsk
    exact ⟨sk, hsk, ha', hb', hc'⟩
  let cyc : Nat → State := fun k => (hs0_act k).choose
  have hcyc_def : ∀ k, stepN k s0 = some (cyc k) := fun k => (hs0_act k).choose_spec.1
  have hcyc_ne : ∀ k (p : Player), pileOf p (cyc k) ≠ [] := by
    intro k p; have ⟨_, ha', hb', hc'⟩ := (hs0_act k).choose_spec; cases p <;> assumption
  have hcyc_step : ∀ k, step (cyc k) = some (cyc (k + 1)) := by
    intro k
    have h1 := hcyc_def (k + 1); rw [stepN_add, hcyc_def k] at h1
    simp only [Option.bind, stepN] at h1
    cases hs : step (cyc k) with
    | none => rw [hs] at h1; contradiction
    | some nxt => rw [hs] at h1; exact congrArg some (Option.some.inj h1)
  have hcyc_per : ∀ k, cyc (k + per) = cyc k := by
    intro k
    have h1 : stepN (per + k) s0 = some (cyc (k + per)) := by rw [Nat.add_comm]; exact hcyc_def (k + per)
    rw [stepN_add, hs0_cyc] at h1; simp only [Option.bind] at h1; rw [hcyc_def k] at h1
    exact Option.some.inj h1.symm
  have hcyc_deck : ∀ k, IsPartitionOfDeck n (cyc k) := fun k => stepN_preserves_deck hs0_deck (hcyc_def k)
  let M : Player → Nat := fun p => cycleMax p cyc per
  have hM : ∀ p k, M p ∈ pileOf p (cyc k) :=
    fun p => mem_pile_stays_on_cycle hper hcyc_step hcyc_per p (fun k => hcyc_ne k p)
  have htail : ∀ p k, tailAfter (M p) (pileOf p (cyc k)) % 3 = 2 :=
    fun p => tailAfter_mod3_eq_two hper hcyc_deck hcyc_step hcyc_per p (M p) (hM p)
  have heq_cyc : ∀ k, (cyc k).pA.length % 3 = (cyc k).pB.length % 3 ∧
                      (cyc k).pB.length % 3 = (cyc k).pC.length % 3 := by
    intro k
    have hreach : stepN (a + k) (deal cards) = some (cyc k) := by
      rw [stepN_add, hst a]; simp only [Option.bind]; exact hcyc_def k
    exact stepN_preserves_equal_mod3 hreach heq0.1 heq0.2
  -- Shift by `d ∈ {0, 1, 2}` so all three pile lengths are `≡ 2 (mod 3)`
  have hshift : ∃ k, (cyc k).pA.length % 3 = 2 ∧ (cyc k).pB.length % 3 = 2 ∧ (cyc k).pC.length % 3 = 2 := by
    have h01 := step_sizes_mod3 (hcyc_step 0)
    have h12 := step_sizes_mod3 (hcyc_step 1)
    simp only [Nat.zero_add] at h01
    have h12' : ((cyc 2).pA.length + 1) % 3 = (cyc 1).pA.length % 3 := h12.1
    have hcases : (cyc 0).pA.length % 3 = 0 ∨ (cyc 0).pA.length % 3 = 1 ∨ (cyc 0).pA.length % 3 = 2 := by omega
    rcases hcases with h | h | h
    · refine ⟨1, by omega, ?_, ?_⟩
      · have := heq_cyc 1; omega
      · have := heq_cyc 1; omega
    · refine ⟨2, by omega, ?_, ?_⟩
      · have := heq_cyc 2; omega
      · have := heq_cyc 2; omega
    · refine ⟨0, h, ?_, ?_⟩
      · have := heq_cyc 0; omega
      · have := heq_cyc 0; omega
  obtain ⟨k, hmA, hmB, hmC⟩ := hshift
  have hsum : (cyc k).pA.length + (cyc k).pB.length + (cyc k).pC.length = n := by
    have := (hcyc_deck k).1; simp only [List.length_append] at this; exact this
  have hAT := idxOf_add_tailAfter (hM .A k)
  have hBT := idxOf_add_tailAfter (hM .B k)
  have hCT := idxOf_add_tailAfter (hM .C k)
  have htA := htail .A k; have htB := htail .B k; have htC := htail .C k
  have hdAB := distinct_depths_on_cycle hcyc_deck hcyc_step hM _ k .A .B (by decide) rfl
  have hdAC := distinct_depths_on_cycle hcyc_deck hcyc_step hM _ k .A .C (by decide) rfl
  have hdBC := distinct_depths_on_cycle hcyc_deck hcyc_step hM _ k .B .C (by decide) rfl
  simp only [pileOf] at hAT hBT hCT htA htB htC hdAB hdAC hdBC
  omega

/-! ### Part 2: Cyclic player rotation `rotLeft` and bridge to `BatailleN19Dag` -/

def rotLeft (s : State) : State := ⟨s.pB, s.pC, s.pA⟩

theorem sort3Desc_rotLeft {a b c : Nat} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    sort3Desc b c a = sort3Desc a b c := by
  unfold sort3Desc
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ c <;> by_cases h3 : a ≥ c <;>
    by_cases h4 : c ≥ a <;> by_cases h5 : b ≥ a <;> by_cases h6 : c ≥ b <;>
    simp [h1, h2, h3, h4, h5] <;> omega

theorem step_rotLeft {n : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : step s = some s') :
    step (rotLeft s) = some (rotLeft s') := by
  cases s with
  | mk pA pB pC =>
    cases pA with
    | nil => simp [step] at hstep
    | cons a ra =>
      cases pB with
      | nil => simp [step] at hstep
      | cons b rb =>
        cases pC with
        | nil => simp [step] at hstep
        | cons c rc =>
          have hnd := hdeck.2.1; simp only at hnd
          rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd
          rcases hnd with ⟨_, ⟨_, _, hBC⟩, hABC⟩
          have hab : a ≠ b := fun h => hABC a (List.mem_cons_self ..) (List.mem_append_left _ (h ▸ List.mem_cons_self ..))
          have hac : a ≠ c := fun h => hABC a (List.mem_cons_self ..) (List.mem_append_right _ (h ▸ List.mem_cons_self ..))
          have hbc : b ≠ c := fun h => hBC b (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
          have htr := sort3Desc_rotLeft hab hac hbc
          simp only [step, rotLeft] at hstep ⊢
          rw [htr]
          by_cases hA : a ≥ b ∧ a ≥ c
          · have hB : ¬ (b ≥ c ∧ b ≥ a) := by omega
            have hC : ¬ (c ≥ b ∧ c ≥ a) := by omega
            simp only [hA, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            simp [hB, hC]
          · simp only [hA, ↓reduceIte] at hstep
            by_cases hB : b ≥ a ∧ b ≥ c
            · have hB' : b ≥ c ∧ b ≥ a := ⟨hB.2, hB.1⟩
              simp only [hB, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp [hB']
            · have hB' : ¬ (b ≥ c ∧ b ≥ a) := by omega
              have hC' : c ≥ b ∧ c ≥ a := by omega
              simp only [hB, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp [hB', hC']

theorem rotLeft_preserves_deck {n : Nat} {s : State} (hdeck : IsPartitionOfDeck n s) :
    IsPartitionOfDeck n (rotLeft s) := by
  obtain ⟨hlen, hnd, hbound⟩ := hdeck
  refine ⟨?_, ?_, ?_⟩
  · simp only [rotLeft, List.length_append] at hlen ⊢; omega
  · simp only [rotLeft]
    rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd ⊢
    rcases hnd with ⟨hA, ⟨hB, hC, hBC⟩, hABC⟩
    refine ⟨hB, ⟨hC, hA, fun x hxc hxa => hABC x hxa (List.mem_append_right _ hxc)⟩, ?_⟩
    intro x hxb hxca
    rcases List.mem_append.mp hxca with hxc | hxa
    · exact hBC x hxb hxc
    · exact hABC x hxa (List.mem_append_left _ hxb)
  · intro c hc
    simp only [rotLeft, List.mem_append] at hc
    rcases hc with (hb | hc') | ha
    · exact hbound c (by simp [hb])
    · exact hbound c (by simp [hc'])
    · exact hbound c (by simp [ha])

theorem stepN_rotLeft {n k : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : stepN k s = some s') :
    stepN k (rotLeft s) = some (rotLeft s') := by
  induction k generalizing s with
  | zero => cases hstep; rfl
  | succ k ih =>
    simp only [stepN] at hstep ⊢
    cases h1 : step s with
    | none => rw [h1] at hstep; contradiction
    | some s1 =>
      rw [h1] at hstep
      rw [step_rotLeft hdeck h1]
      exact ih (step_preserves_deck hdeck h1) hstep

theorem rotLeft_activeForever {n : Nat} {s : State}
    (hdeck : IsPartitionOfDeck n s) (hact : ActiveForever s) :
    ActiveForever (rotLeft s) := by
  intro k
  obtain ⟨sk, hsk, ha, hb, hc⟩ := hact k
  exact ⟨rotLeft sk, stepN_rotLeft hdeck hsk, hb, hc, ha⟩

/-- Map `ThreePlayerWar.State` to `BatailleN19Dag.State`. -/
def toDagState (s : State) : BatailleN19Dag.State := (s.pA, s.pB, s.pC)

theorem sort3Desc_eq_sortDesc3 (a b c : Nat) :
    sort3Desc a b c = BatailleN19Dag.sortDesc3 a b c := rfl

theorem step_eq_roundStep {n : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : step s = some s') :
    BatailleN19Dag.roundStep (toDagState s) = some (toDagState s') := by
  cases s with
  | mk pA pB pC =>
    cases pA with
    | nil => simp [step] at hstep
    | cons a ra =>
      cases pB with
      | nil => simp [step] at hstep
      | cons b rb =>
        cases pC with
        | nil => simp [step] at hstep
        | cons c rc =>
          have hnd := hdeck.2.1; simp only at hnd
          rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd
          rcases hnd with ⟨_, ⟨_, _, hBC⟩, hABC⟩
          have hab : a ≠ b := fun h => hABC a (List.mem_cons_self ..) (List.mem_append_left _ (h ▸ List.mem_cons_self ..))
          have hac : a ≠ c := fun h => hABC a (List.mem_cons_self ..) (List.mem_append_right _ (h ▸ List.mem_cons_self ..))
          have hbc : b ≠ c := fun h => hBC b (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
          simp only [step] at hstep
          simp only [toDagState, BatailleN19Dag.roundStep, BatailleN19Dag.roundWinner, ← sort3Desc_eq_sortDesc3]
          by_cases hA : a ≥ b ∧ a ≥ c
          · have hA' : a > b ∧ a > c := by omega
            simp only [hA, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            simp [hA']
          · have hA' : ¬ (a > b ∧ a > c) := by omega
            simp only [hA, ↓reduceIte] at hstep
            by_cases hB : b ≥ a ∧ b ≥ c
            · have hB' : b > a ∧ b > c := by omega
              simp only [hB, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp [hA', hB']
            · have hB' : ¬ (b > a ∧ b > c) := by omega
              simp only [hB, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp [hA', hB']

/-- All valid reference `Vec6` of total deck size `n` with residues `(r0, 0, 0)` mod 3,
    `s_p ≥ i_p + 3`, `i_p ≡ s_p (mod 3)`, and pairwise distinct depths `i0, i1, i2`. -/
def initVecs (n r0 : Nat) : List BatailleN19Dag.Vec6 :=
  (List.range (n + 1)).flatMap fun s0 =>
    if s0 < 3 || s0 % 3 != r0 then [] else
    (List.range (n + 1 - s0)).flatMap fun s1 =>
      if s1 < 3 || s1 % 3 != 0 then [] else
      let s2 := n - s0 - s1
      if s2 < 3 || s2 % 3 != 0 then [] else
      (List.range s0).flatMap fun i0 =>
        if i0 + 3 > s0 || i0 % 3 != r0 then [] else
        (List.range s1).flatMap fun i1 =>
          if i1 + 3 > s1 || i1 % 3 != 0 || i1 == i0 then [] else
          (List.range s2).flatMap fun i2 =>
            if i2 + 3 > s2 || i2 % 3 != 0 || i2 == i0 || i2 == i1 then [] else
            [(s0, s1, s2, i0, i1, i2)]

theorem mem_initVecs {n r0 s0 s1 s2 i0 i1 i2 : Nat}
    (hsum : s0 + s1 + s2 = n)
    (hs0 : 3 ≤ s0) (hs1 : 3 ≤ s1) (hs2 : 3 ≤ s2)
    (hr0 : s0 % 3 = r0) (hr1 : s1 % 3 = 0) (hr2 : s2 % 3 = 0)
    (hi0 : i0 + 3 ≤ s0) (hi1 : i1 + 3 ≤ s1) (hi2 : i2 + 3 ≤ s2)
    (hir0 : i0 % 3 = r0) (hir1 : i1 % 3 = 0) (hir2 : i2 % 3 = 0)
    (hd01 : i0 ≠ i1) (hd02 : i0 ≠ i2) (hd12 : i1 ≠ i2) :
    (s0, s1, s2, i0, i1, i2) ∈ initVecs n r0 := by
  unfold initVecs
  rw [List.mem_flatMap]; refine ⟨s0, List.mem_range.mpr (by omega), ?_⟩
  have c0 : (s0 < 3 || s0 % 3 != r0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨s1, List.mem_range.mpr (by omega), ?_⟩
  have c1 : (s1 < 3 || s1 % 3 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  have hs2eq : n - s0 - s1 = s2 := by omega
  rw [hs2eq]
  have c2 : (s2 < 3 || s2 % 3 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨i0, List.mem_range.mpr (by omega), ?_⟩
  have ci0 : (i0 + 3 > s0 || i0 % 3 != r0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  simp only [ci0, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨i1, List.mem_range.mpr (by omega), ?_⟩
  have ci1 : (i1 + 3 > s1 || i1 % 3 != 0 || i1 == i0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; omega
  simp only [ci1, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨i2, List.mem_range.mpr (by omega), ?_⟩
  have ci2 : (i2 + 3 > s2 || i2 % 3 != 0 || i2 == i0 || i2 == i1) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; omega
  simp only [ci2, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_singleton_self _

theorem initVecs_min3 {n r0 : Nat} :
    ∀ v ∈ initVecs n r0, BatailleN19Dag.Vec6Min3 v = true := by
  intro v hv
  simp only [initVecs, List.mem_flatMap] at hv
  rcases hv with ⟨s0, _, h0⟩
  split at h0; · simp at h0
  · rename_i c0
    simp only [List.mem_flatMap] at h0
    rcases h0 with ⟨s1, _, h1⟩
    split at h1; · simp at h1
    · rename_i c1
      split at h1; · simp at h1
      · rename_i c2
        simp only [List.mem_flatMap] at h1
        rcases h1 with ⟨i0, _, h2⟩
        split at h2; · simp at h2
        · simp only [List.mem_flatMap] at h2
          rcases h2 with ⟨i1, _, h3⟩
          split at h3; · simp at h3
          · simp only [List.mem_flatMap] at h3
            rcases h3 with ⟨i2, _, h4⟩
            split at h4; · simp at h4
            · simp only [List.mem_singleton] at h4; subst h4
              simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at c0 c1 c2
              simp only [BatailleN19Dag.Vec6Min3, Bool.and_eq_true, decide_eq_true_eq]
              omega

private theorem mod3_shift_exists :
    ∀ r0 ∈ ([1, 2] : List Nat), ∀ a ∈ ([0, 1, 2] : List Nat),
    ∀ b ∈ ([0, 1, 2] : List Nat), ∀ c ∈ ([0, 1, 2] : List Nat),
    (a + b + c) % 3 = r0 →
      ((a = r0 ∧ b = 0 ∧ c = 0) ∨ (b = r0 ∧ c = 0 ∧ a = 0) ∨ (c = r0 ∧ a = 0 ∧ b = 0)) ∨
      (((a + 2) % 3 = r0 ∧ (b + 2) % 3 = 0 ∧ (c + 2) % 3 = 0) ∨
       ((b + 2) % 3 = r0 ∧ (c + 2) % 3 = 0 ∧ (a + 2) % 3 = 0) ∨
       ((c + 2) % 3 = r0 ∧ (a + 2) % 3 = 0 ∧ (b + 2) % 3 = 0)) ∨
      (((a + 1) % 3 = r0 ∧ (b + 1) % 3 = 0 ∧ (c + 1) % 3 = 0) ∨
       ((b + 1) % 3 = r0 ∧ (c + 1) % 3 = 0 ∧ (a + 1) % 3 = 0) ∨
       ((c + 1) % 3 = r0 ∧ (a + 1) % 3 = 0 ∧ (b + 1) % 3 = 0)) := by decide

/-- Any `ActiveForever` state of `n` cards with `n % 3 = r0` (`r0 = 1` or `2`) produces a
    `BatailleN19Dag.PhaseRun` inside `phasesOf (coreFrom (initVecs n r0))`. -/
theorem core_exists_phaseRun {n r0 : Nat} (hr0_val : r0 = 1 ∨ r0 = 2) (hmod_n : n % 3 = r0)
    {s : State} (hdeck : IsPartitionOfDeck n s) (hact : ActiveForever s) :
    ∃ M f,
      BatailleN19Dag.PhaseRun (BatailleN19Dag.phasesOf (BatailleN19Dag.coreFrom (initVecs n r0))) M 0 f ∧
      (∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup) := by
  -- First find a cyclic state with residues `(r0, 0, 0)` up to shift (`0..2`) and `rotLeft` (`0..2`)
  obtain ⟨s0, per, hper, hs0_deck, hs0_cyc, hs0_act⟩ := activeForever_exists_cycle hdeck hact
  have hsum0 : s0.pA.length + s0.pB.length + s0.pC.length = n := by
    have := hs0_deck.1; simp only [List.length_append] at this; exact this
  -- Every 3 residues summing to `r0 ∈ {1, 2}` mod 3 become a permutation of `(r0, 0, 0)` after `d ∈ {0, 1, 2}` steps!
  have hrot_shift : ∃ s1 : State,
      IsPartitionOfDeck n s1 ∧
      stepN per s1 = some s1 ∧
      (∀ k, ∃ sk, stepN k s1 = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ []) ∧
      s1.pA.length % 3 = r0 ∧ s1.pB.length % 3 = 0 ∧ s1.pC.length % 3 = 0 := by
    obtain ⟨s_1, hs_1, _, _, _⟩ := hs0_act 1
    obtain ⟨s_2, hs_2, _, _, _⟩ := hs0_act 2
    have hstep01 : step s0 = some s_1 := by
      simp only [stepN] at hs_1; cases h : step s0 with | none => rw [h] at hs_1; simp at hs_1 | some x => rw [h] at hs_1; simpa using hs_1
    have hstep12 : step s_1 = some s_2 := by
      have h2 := hs_2; rw [show (2 : Nat) = 1 + 1 from rfl, stepN_add, hs_1] at h2
      simp only [Option.bind, stepN] at h2
      cases h : step s_1 with | none => rw [h] at h2; simp at h2 | some x => rw [h] at h2; simpa using h2
    have hm01 := step_sizes_mod3 hstep01
    have hm12 := step_sizes_mod3 hstep12
    -- Helper: shifting `s0` by `d` preserves cycle properties
    have hmk_shift : ∀ d sd, stepN d s0 = some sd →
        IsPartitionOfDeck n sd ∧ stepN per sd = some sd ∧
        (∀ k, ∃ sk, stepN k sd = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ []) := by
      intro d sd hsd
      refine ⟨stepN_preserves_deck hs0_deck hsd, ?_, ?_⟩
      · have h1 : stepN (d + per) s0 = some sd := by
          rw [Nat.add_comm, stepN_add, hs0_cyc]; exact hsd
        rw [stepN_add, hsd] at h1; exact h1
      · intro k
        obtain ⟨sk, hsk, ha, hb, hc⟩ := hs0_act (d + k)
        rw [stepN_add, hsd] at hsk; exact ⟨sk, hsk, ha, hb, hc⟩
    -- Helper: applying `rotLeft` preserves cycle properties
    have hmk_rot : ∀ sd, IsPartitionOfDeck n sd → stepN per sd = some sd →
        (∀ k, ∃ sk, stepN k sd = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ []) →
        IsPartitionOfDeck n (rotLeft sd) ∧ stepN per (rotLeft sd) = some (rotLeft sd) ∧
        (∀ k, ∃ sk, stepN k (rotLeft sd) = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ []) := by
      intro sd hd_sd hcyc_sd hact_sd
      refine ⟨rotLeft_preserves_deck hd_sd, stepN_rotLeft hd_sd hcyc_sd, fun k => ?_⟩
      obtain ⟨sk, hsk, ha, hb, hc⟩ := hact_sd k
      exact ⟨rotLeft sk, stepN_rotLeft hd_sd hsk, hb, hc, ha⟩
    -- Find `d ∈ {0, 1, 2}` so two residues are `0` and one is `r0`
    have hex_d : ∃ sd, IsPartitionOfDeck n sd ∧ stepN per sd = some sd ∧
        (∀ k, ∃ sk, stepN k sd = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ []) ∧
        ((sd.pA.length % 3 = r0 ∧ sd.pB.length % 3 = 0 ∧ sd.pC.length % 3 = 0) ∨
         (sd.pB.length % 3 = r0 ∧ sd.pC.length % 3 = 0 ∧ sd.pA.length % 3 = 0) ∨
         (sd.pC.length % 3 = r0 ∧ sd.pA.length % 3 = 0 ∧ sd.pB.length % 3 = 0)) := by
      by_cases h0 : (s0.pA.length % 3 = r0 ∧ s0.pB.length % 3 = 0 ∧ s0.pC.length % 3 = 0) ∨
                    (s0.pB.length % 3 = r0 ∧ s0.pC.length % 3 = 0 ∧ s0.pA.length % 3 = 0) ∨
                    (s0.pC.length % 3 = r0 ∧ s0.pA.length % 3 = 0 ∧ s0.pB.length % 3 = 0)
      · exact ⟨s0, hs0_deck, hs0_cyc, hs0_act, h0⟩
      · by_cases h1 : (s_1.pA.length % 3 = r0 ∧ s_1.pB.length % 3 = 0 ∧ s_1.pC.length % 3 = 0) ∨
                      (s_1.pB.length % 3 = r0 ∧ s_1.pC.length % 3 = 0 ∧ s_1.pA.length % 3 = 0) ∨
                      (s_1.pC.length % 3 = r0 ∧ s_1.pA.length % 3 = 0 ∧ s_1.pB.length % 3 = 0)
        · have ⟨hd1, hc1, ha1⟩ := hmk_shift 1 s_1 hs_1
          exact ⟨s_1, hd1, hc1, ha1, h1⟩
        · have ⟨hd2, hc2, ha2⟩ := hmk_shift 2 s_2 hs_2
          refine ⟨s_2, hd2, hc2, ha2, ?_⟩
          have hmem3 : ∀ x, x < 3 → x ∈ ([0, 1, 2] : List Nat) := fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hr_mem : r0 ∈ ([1, 2] : List Nat) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr0_val
          have horb := mod3_shift_exists r0 hr_mem
            (s0.pA.length % 3) (hmem3 _ (Nat.mod_lt _ (by omega)))
            (s0.pB.length % 3) (hmem3 _ (Nat.mod_lt _ (by omega)))
            (s0.pC.length % 3) (hmem3 _ (Nat.mod_lt _ (by omega)))
            (by omega)
          have h1A : s_1.pA.length % 3 = (s0.pA.length % 3 + 2) % 3 := by omega
          have h1B : s_1.pB.length % 3 = (s0.pB.length % 3 + 2) % 3 := by omega
          have h1C : s_1.pC.length % 3 = (s0.pC.length % 3 + 2) % 3 := by omega
          have h2A : s_2.pA.length % 3 = (s0.pA.length % 3 + 1) % 3 := by omega
          have h2B : s_2.pB.length % 3 = (s0.pB.length % 3 + 1) % 3 := by omega
          have h2C : s_2.pC.length % 3 = (s0.pC.length % 3 + 1) % 3 := by omega
          rcases horb with h | h | h
          · exact absurd h h0
          · exact absurd (by simpa [h1A, h1B, h1C] using h) h1
          · simpa [h2A, h2B, h2C] using h
    obtain ⟨sd, hd_sd, hc_sd, ha_sd, hcase⟩ := hex_d
    rcases hcase with ⟨hA, hB, hC⟩ | ⟨hB, hC, hA⟩ | ⟨hC, hA, hB⟩
    · exact ⟨sd, hd_sd, hc_sd, ha_sd, hA, hB, hC⟩
    · have ⟨hd1, hc1, ha1⟩ := hmk_rot sd hd_sd hc_sd ha_sd
      exact ⟨rotLeft sd, hd1, hc1, ha1, hB, hC, hA⟩
    · have ⟨hd1, hc1, ha1⟩ := hmk_rot sd hd_sd hc_sd ha_sd
      have ⟨hd2, hc2, ha2⟩ := hmk_rot (rotLeft sd) hd1 hc1 ha1
      exact ⟨rotLeft (rotLeft sd), hd2, hc2, ha2, hC, hA, hB⟩
  obtain ⟨s1, hs1_deck, hs1_cyc, hs1_act, hs1_rA, hs1_rB, hs1_rC⟩ := hrot_shift
  let cyc : Nat → State := fun k => (hs1_act k).choose
  have hcyc_def : ∀ k, stepN k s1 = some (cyc k) := fun k => (hs1_act k).choose_spec.1
  have hcyc_ne : ∀ k (p : Player), pileOf p (cyc k) ≠ [] := by
    intro k p; have ⟨_, ha', hb', hc'⟩ := (hs1_act k).choose_spec; cases p <;> assumption
  have hcyc_step : ∀ k, step (cyc k) = some (cyc (k + 1)) := by
    intro k
    have h1 := hcyc_def (k + 1); rw [stepN_add, hcyc_def k] at h1
    simp only [Option.bind, stepN] at h1
    cases hs : step (cyc k) with
    | none => rw [hs] at h1; contradiction
    | some nxt => rw [hs] at h1; exact congrArg some (Option.some.inj h1)
  have hcyc_per : ∀ k, cyc (k + per) = cyc k := by
    intro k
    have h1 : stepN (per + k) s1 = some (cyc (k + per)) := by rw [Nat.add_comm]; exact hcyc_def (k + per)
    rw [stepN_add, hs1_cyc] at h1; simp only [Option.bind] at h1; rw [hcyc_def k] at h1
    exact Option.some.inj h1.symm
  have hcyc_deck : ∀ k, IsPartitionOfDeck n (cyc k) := fun k => stepN_preserves_deck hs1_deck (hcyc_def k)
  let M : Player → Nat := fun p => cycleMax p cyc per
  have hM : ∀ p k, M p ∈ pileOf p (cyc k) :=
    fun p => mem_pile_stays_on_cycle hper hcyc_step hcyc_per p (fun k => hcyc_ne k p)
  have htail : ∀ p k, tailAfter (M p) (pileOf p (cyc k)) % 3 = 2 :=
    fun p => tailAfter_mod3_eq_two hper hcyc_deck hcyc_step hcyc_per p (M p) (hM p)
  have hle_all : ∀ p k, ∀ x ∈ pileOf p (cyc k), x ≤ M p := by
    intro p k x hx
    have hdm := Nat.div_add_mod k per
    have hdiv : k = k % per + per * (k / per) := by omega
    have hmod : cyc k = cyc (k % per) := by
      conv => lhs; rw [hdiv]
      exact cyc_add_mul hcyc_per (k % per) (k / per)
    rw [hmod] at hx
    exact le_cycleMax p cyc per (k % per) (Nat.mod_lt _ hper) x hx
  have hres3 : ∀ t, (cyc (3 * t)).pA.length % 3 = r0 ∧
                    (cyc (3 * t)).pB.length % 3 = 0 ∧
                    (cyc (3 * t)).pC.length % 3 = 0 := by
    intro t
    induction t with
    | zero =>
      have h0 : cyc 0 = s1 := Option.some.inj (hcyc_def 0).symm
      rw [h0]; exact ⟨hs1_rA, hs1_rB, hs1_rC⟩
    | succ t ih =>
      have m0 := step_sizes_mod3 (hcyc_step (3 * t))
      have m1 := step_sizes_mod3 (hcyc_step (3 * t + 1))
      have m2 := step_sizes_mod3 (hcyc_step (3 * t + 2))
      have h12 : 3 * t + 1 + 1 = 3 * t + 2 := by omega
      rw [h12] at m1
      have heq : 3 * (t + 1) = 3 * t + 2 + 1 := by omega
      rw [heq]; omega
  -- Build a `PhaseRun (phasesOf (initVecs n r0)) (M .A, M .B, M .C) 0 (fun t => toDagState (cyc t))`
  let f : Nat → BatailleN19Dag.State := fun t => toDagState (cyc t)
  have hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup := fun t => (hcyc_deck t).2.1
  have hstep_dag : ∀ t, BatailleN19Dag.roundStep (f t) = some (f (t + 1)) :=
    fun t => step_eq_roundStep (hcyc_deck t) (hcyc_step t)
  have hstateVec : ∀ t, BatailleN19Dag.StateHasVec (f t) (M .A, M .B, M .C)
      ((cyc t).pA.length, (cyc t).pB.length, (cyc t).pC.length,
       idxOf (M .A) (cyc t).pA, idxOf (M .B) (cyc t).pB, idxOf (M .C) (cyc t).pC) := by
    intro t
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact idxOf_eq_concretePos (hM .A t)
    · exact idxOf_eq_concretePos (hM .B t)
    · exact idxOf_eq_concretePos (hM .C t)
  have hwin_M : ∀ t a pa b pb c pc, f t = (a :: pa, b :: pb, c :: pc) →
      (a = M .A → BatailleN19Dag.roundWinner a b c = 0) ∧
      (b = M .B → BatailleN19Dag.roundWinner a b c = 1) ∧
      (c = M .C → BatailleN19Dag.roundWinner a b c = 2) := by
    intro t a pa b pb c pc hft
    have hct : cyc t = ⟨a :: pa, b :: pb, c :: pc⟩ := by
      cases h0 : cyc t; simp [f, toDagState, h0] at hft; rcases hft with ⟨rfl, rfl, rfl⟩; rfl
    have hst1 := hcyc_step t
    have hnd := (hcyc_deck t).2.1; rw [hct] at hnd
    have ⟨hab, hac, hbc, ha_pa, hb_pb, hc_pc⟩ := BatailleN19Dag.nodup_three_heads hnd
    refine ⟨?_, ?_, ?_⟩
    · intro haM
      have hstay := hM .A (t + 1)
      have hsz := step_sizes_of_head_max (hcyc_deck t) hst1 (by rw [hct]; simp [pileOf, haM]) hstay
      have hst_dag := hstep_dag t; rw [hft] at hst_dag
      simp only [BatailleN19Dag.roundStep] at hst_dag
      by_cases hw0 : BatailleN19Dag.roundWinner a b c == 0
      · exact eq_of_beq hw0
      · exfalso
        have hlen1 := hsz.1; rw [hct] at hlen1; simp only [pileOf, List.length_cons] at hlen1
        by_cases hw1 : BatailleN19Dag.roundWinner a b c == 1
        · simp only [hw0, hw1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst_dag
          have hpa_len : (cyc (t + 1)).pA.length = pa.length := by
            have := congrArg (fun x : BatailleN19Dag.State => x.1.length) hst_dag
            simpa [f, toDagState] using this.symm
          omega
        · simp only [hw0, hw1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst_dag
          have hpa_len : (cyc (t + 1)).pA.length = pa.length := by
            have := congrArg (fun x : BatailleN19Dag.State => x.1.length) hst_dag
            simpa [f, toDagState] using this.symm
          omega
    · intro hbM
      have hstay := hM .B (t + 1)
      have hsz := step_sizes_of_head_max (hcyc_deck t) hst1 (by rw [hct]; simp [pileOf, hbM]) hstay
      have hst_dag := hstep_dag t; rw [hft] at hst_dag
      simp only [BatailleN19Dag.roundStep] at hst_dag
      by_cases hw1 : BatailleN19Dag.roundWinner a b c == 1
      · exact eq_of_beq hw1
      · exfalso
        have hlen1 := hsz.1; rw [hct] at hlen1; simp only [pileOf, List.length_cons] at hlen1
        by_cases hw0 : BatailleN19Dag.roundWinner a b c == 0
        · simp only [hw0, ↓reduceIte, Option.some.injEq] at hst_dag
          have hpb_len : (cyc (t + 1)).pB.length = pb.length := by
            have := congrArg (fun x : BatailleN19Dag.State => x.2.1.length) hst_dag
            simpa [f, toDagState] using this.symm
          omega
        · simp only [hw0, hw1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst_dag
          have hpb_len : (cyc (t + 1)).pB.length = pb.length := by
            have := congrArg (fun x : BatailleN19Dag.State => x.2.1.length) hst_dag
            simpa [f, toDagState] using this.symm
          omega
    · intro hcM
      have hstay := hM .C (t + 1)
      have hsz := step_sizes_of_head_max (hcyc_deck t) hst1 (by rw [hct]; simp [pileOf, hcM]) hstay
      have hst_dag := hstep_dag t; rw [hft] at hst_dag
      simp only [BatailleN19Dag.roundStep] at hst_dag
      by_cases hw0 : BatailleN19Dag.roundWinner a b c == 0
      · exfalso
        have hlen1 := hsz.1; rw [hct] at hlen1; simp only [pileOf, List.length_cons] at hlen1
        simp only [hw0, ↓reduceIte, Option.some.injEq] at hst_dag
        have hpc_len : (cyc (t + 1)).pC.length = pc.length := by
          have := congrArg (fun x : BatailleN19Dag.State => x.2.2.length) hst_dag
          simpa [f, toDagState] using this.symm
        omega
      · by_cases hw1 : BatailleN19Dag.roundWinner a b c == 1
        · exfalso
          have hlen1 := hsz.1; rw [hct] at hlen1; simp only [pileOf, List.length_cons] at hlen1
          simp only [hw0, hw1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst_dag
          have hpc_len : (cyc (t + 1)).pC.length = pc.length := by
            have := congrArg (fun x : BatailleN19Dag.State => x.2.2.length) hst_dag
            simpa [f, toDagState] using this.symm
          omega
        · have hw_lt : BatailleN19Dag.roundWinner a b c < 3 := by
            simp only [BatailleN19Dag.roundWinner]; split; omega; split; omega; omega
          have hne0 : BatailleN19Dag.roundWinner a b c ≠ 0 := fun h => hw0 (by rw [h]; rfl)
          have hne1 : BatailleN19Dag.roundWinner a b c ≠ 1 := fun h => hw1 (by rw [h]; rfl)
          omega
  have hmem_init : ∀ t, ((cyc (3 * t)).pA.length, (cyc (3 * t)).pB.length, (cyc (3 * t)).pC.length,
      idxOf (M .A) (cyc (3 * t)).pA, idxOf (M .B) (cyc (3 * t)).pB, idxOf (M .C) (cyc (3 * t)).pC) ∈ initVecs n r0 := by
    intro t
    have hsum := (hcyc_deck (3 * t)).1; simp only [List.length_append] at hsum
    have ⟨hrA, hrB, hrC⟩ := hres3 t
    have hAT := idxOf_add_tailAfter (hM .A (3 * t))
    have hBT := idxOf_add_tailAfter (hM .B (3 * t))
    have hCT := idxOf_add_tailAfter (hM .C (3 * t))
    have htA := htail .A (3 * t); have htB := htail .B (3 * t); have htC := htail .C (3 * t)
    have hdAB := distinct_depths_on_cycle hcyc_deck hcyc_step hM _ (3 * t) .A .B (by decide) rfl
    have hdAC := distinct_depths_on_cycle hcyc_deck hcyc_step hM _ (3 * t) .A .C (by decide) rfl
    have hdBC := distinct_depths_on_cycle hcyc_deck hcyc_step hM _ (3 * t) .B .C (by decide) rfl
    simp only [pileOf] at hAT hBT hCT htA htB htC hdAB hdAC hdBC
    exact mem_initVecs hsum (by omega) (by omega) (by omega) hrA hrB hrC
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Ne.symm hdAB) (Ne.symm hdAC) (Ne.symm hdBC)
  have hge3 : ∀ k, 3 ≤ (cyc k).pA.length ∧ 3 ≤ (cyc k).pB.length ∧ 3 ≤ (cyc k).pC.length := by
    intro k
    have hAT := idxOf_add_tailAfter (hM .A k); have htA := htail .A k
    have hBT := idxOf_add_tailAfter (hM .B k); have htB := htail .B k
    have hCT := idxOf_add_tailAfter (hM .C k); have htC := htail .C k
    simp only [pileOf] at hAT hBT hCT htA htB htC; omega
  have hrel_step : ∀ t, ∃ w, w < 3 ∧
      BatailleN19Dag.relaxedStep
        ((cyc t).pA.length, (cyc t).pB.length, (cyc t).pC.length,
         idxOf (M .A) (cyc t).pA, idxOf (M .B) (cyc t).pB, idxOf (M .C) (cyc t).pC) w =
      some ((cyc (t + 1)).pA.length, (cyc (t + 1)).pB.length, (cyc (t + 1)).pC.length,
         idxOf (M .A) (cyc (t + 1)).pA, idxOf (M .B) (cyc (t + 1)).pB, idxOf (M .C) (cyc (t + 1)).pC) := by
    intro t
    have hst_dag := hstep_dag t
    rcases hft : f t with ⟨pa0, pb0, pc0⟩
    rw [hft] at hst_dag
    cases pa0 with
    | nil => simp [BatailleN19Dag.roundStep] at hst_dag
    | cons a pa =>
      cases pb0 with
      | nil => simp [BatailleN19Dag.roundStep] at hst_dag
      | cons b pb =>
        cases pc0 with
        | nil => simp [BatailleN19Dag.roundStep] at hst_dag
        | cons c pc =>
          have hnd := hdist t; rw [hft] at hnd
          have ⟨hab, hac, hbc, ha_pa, hb_pb, hc_pc⟩ := BatailleN19Dag.nodup_three_heads hnd
          have hrel := BatailleN19Dag.roundStep_relaxedStep (hft ▸ hstateVec t) hst_dag (hstateVec (t + 1))
            (fun h => h ▸ ha_pa) (fun h => h ▸ hb_pb) (fun h => h ▸ hc_pc)
            hab hac hbc
            (hwin_M t a pa b pb c pc hft).1
            (hwin_M t a pa b pb c pc hft).2.1
            (hwin_M t a pa b pb c pc hft).2.2
            (hge3 (t + 1))
          have hwlt : BatailleN19Dag.roundWinner a b c < 3 := by
            simp only [BatailleN19Dag.roundWinner]; split; omega; split; omega; omega
          exact ⟨BatailleN19Dag.roundWinner a b c, hwlt, hrel⟩
  have hr_init : BatailleN19Dag.PhaseRun (BatailleN19Dag.phasesOf (initVecs n r0)) (M .A, M .B, M .C) 0 f := by
    refine ⟨hstep_dag, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      let t := k / 3
      let r := k % 3
      have hk : k = 3 * t + r := by omega
      have hr_c : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      obtain ⟨w0, hw0, hrel0⟩ := hrel_step (3 * t)
      obtain ⟨w1, hw1, hrel1⟩ := hrel_step (3 * t + 1)
      obtain ⟨w2, hw2, hrel2⟩ := hrel_step (3 * t + 2)
      have h3eq : 3 * t + 2 + 1 = 3 * (t + 1) := by omega
      rw [h3eq] at hrel2
      have ⟨hp0, hp1, hp2, _⟩ := BatailleN19Dag.phasesOf_mem_of_triple
        (hmem_init t) (hmem_init (t + 1)) hw0 hw1 hw2 hrel0 hrel1 hrel2
      rcases hr_c with hr0' | hr1' | hr2'
      · refine ⟨_, by rw [hk, hr0']; simpa using hstateVec (3 * t), ?_⟩
        have hmod : (0 + k) % 3 = 0 := by omega
        rw [hmod]; simpa [BatailleN19Dag.getPhase] using hp0
      · refine ⟨_, by rw [hk, hr1']; exact hstateVec (3 * t + 1), ?_⟩
        have hmod : (0 + k) % 3 = 1 := by omega
        rw [hmod]; simpa [BatailleN19Dag.getPhase] using hp1
      · refine ⟨_, by rw [hk, hr2']; exact hstateVec (3 * t + 2), ?_⟩
        have hmod : (0 + k) % 3 = 2 := by omega
        rw [hmod]; simpa [BatailleN19Dag.getPhase] using hp2
    · intro t x hx hne; dsimp only at hne ⊢; have := hle_all .A t x hx; omega
    · intro t x hx hne; dsimp only at hne ⊢; have := hle_all .B t x hx; omega
    · intro t x hx hne; dsimp only at hne ⊢; have := hle_all .C t x hx; omega
    · intro t a pa b pb c pc hft ha; exact (hwin_M t a pa b pb c pc hft).1 ha
    · intro t a pa b pb c pc hft hb; exact (hwin_M t a pa b pb c pc hft).2.1 hb
    · intro t a pa b pb c pc hft hc; exact (hwin_M t a pa b pb c pc hft).2.2 hc
  obtain ⟨k, hrk⟩ := BatailleN19Dag.phaseRun_coreFromFuel (initVecs n r0).length (initVecs n r0)
    hr_init initVecs_min3 hdist
  exact ⟨(M .A, M .B, M .C), fun t => f (t + 3 * k), hrk, fun t => hdist (t + 3 * k)⟩

/-! ### Part 3: Instant refutation of `n = 13, 14, 19` and 6-round descent for `n = 16, 17` -/

private theorem core13_empty : BatailleN19Dag.coreFrom (initVecs 13 1) = [] := by decide
private theorem core14_empty : BatailleN19Dag.coreFrom (initVecs 14 2) = [] := by decide
private theorem core19_eq_K19 : BatailleN19Dag.coreFrom (initVecs 19 1) = BatailleN19Dag.K19 := by decide

private def core16 : List BatailleN19Dag.Vec6 := [(4, 6, 6, 1, 0, 3), (4, 6, 6, 1, 3, 0)]
private def core17 : List BatailleN19Dag.Vec6 := [(5, 6, 6, 2, 0, 3), (5, 6, 6, 2, 3, 0)]

private theorem core16_eq : BatailleN19Dag.coreFrom (initVecs 16 1) = core16 := by decide
private theorem core17_eq : BatailleN19Dag.coreFrom (initVecs 17 2) = core17 := by decide

theorem no_infinite_game_13 : ∀ s : State, IsPartitionOfDeck 13 s → ¬ ActiveForever s := by
  intro s hdeck hact
  obtain ⟨M, f, hr, _⟩ := core_exists_phaseRun (Or.inl rfl) rfl hdeck hact
  rw [core13_empty] at hr
  obtain ⟨v, _, hph⟩ := hr.hvec 0
  simp [BatailleN19Dag.phasesOf, BatailleN19Dag.getPhase] at hph

theorem no_infinite_game_14 : ∀ s : State, IsPartitionOfDeck 14 s → ¬ ActiveForever s := by
  intro s hdeck hact
  obtain ⟨M, f, hr, _⟩ := core_exists_phaseRun (Or.inr rfl) rfl hdeck hact
  rw [core14_empty] at hr
  obtain ⟨v, _, hph⟩ := hr.hvec 0
  simp [BatailleN19Dag.phasesOf, BatailleN19Dag.getPhase] at hph

/-- **No initial partition of 19 cards (even without a deal constraint) admits an all-active
    infinite game of three-player War.** -/
theorem no_infinite_game_19 : ∀ s : State, IsPartitionOfDeck 19 s → ¬ ActiveForever s := by
  intro s hdeck hact
  obtain ⟨M, f, hr, hdist⟩ := core_exists_phaseRun (Or.inl rfl) rfl hdeck hact
  rw [core19_eq_K19] at hr
  exact BatailleN19Dag.no_phaseRun_K19 M f hr hdist

/-- Helper: extract the exact winner `w` and next state from a single step of a `PhaseRun`
    when the phase set forces a unique winner `w0`. -/
private theorem forced_winner_step
    {phases : List BatailleN19Dag.Vec6 × List BatailleN19Dag.Vec6 × List BatailleN19Dag.Vec6}
    {M : Nat × Nat × Nat} {f : Nat → BatailleN19Dag.State}
    (hr : BatailleN19Dag.PhaseRun phases M 0 f)
    (hmin3 : BatailleN19Dag.PhasesMin3 phases = true)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup)
    (t : Nat) {v v' : BatailleN19Dag.Vec6} (w0 : Nat)
    (hv : BatailleN19Dag.StateHasVec (f t) M v)
    (huniq : ∀ w, w < 3 → ∀ u, BatailleN19Dag.relaxedStep v w = some u →
      (BatailleN19Dag.getPhase phases ((t + 1) % 3)).contains u = true → w = w0 ∧ u = v') :
    ∃ a b c pa pb pc,
      f t = (a :: pa, b :: pb, c :: pc) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      BatailleN19Dag.roundWinner a b c = w0 ∧
      BatailleN19Dag.StateHasVec (f (t + 1)) M v' := by
  have hstep := hr.hstep t
  rcases hft : f t with ⟨pa0, pb0, pc0⟩
  rw [hft] at hstep
  cases pa0 with
  | nil => simp [BatailleN19Dag.roundStep] at hstep
  | cons a pa =>
    cases pb0 with
    | nil => simp [BatailleN19Dag.roundStep] at hstep
    | cons b pb =>
      cases pc0 with
      | nil => simp [BatailleN19Dag.roundStep] at hstep
      | cons c pc =>
        have hnd := hdist t; rw [hft] at hnd
        have ⟨hab, hac, hbc, ha_pa, hb_pb, hc_pc⟩ := BatailleN19Dag.nodup_three_heads hnd
        obtain ⟨u, hu, hu_ph⟩ := hr.hvec (t + 1)
        have ⟨h1, h2, h3⟩ := BatailleN19Dag.phasesMin3_getPhase hmin3 hu_ph
        have hs3 : 3 ≤ (f (t + 1)).1.length ∧ 3 ≤ (f (t + 1)).2.1.length ∧ 3 ≤ (f (t + 1)).2.2.length := by
          rcases hu with ⟨e1, e2, e3, _, _, _⟩; omega
        have hrel := BatailleN19Dag.roundStep_relaxedStep (hft ▸ hv) hstep hu
          (fun h => h ▸ ha_pa) (fun h => h ▸ hb_pb) (fun h => h ▸ hc_pc)
          hab hac hbc
          (fun h => hr.hwin0 t a pa b pb c pc hft h)
          (fun h => hr.hwin1 t a pa b pb c pc hft h)
          (fun h => hr.hwin2 t a pa b pb c pc hft h)
          hs3
        have hwlt : BatailleN19Dag.roundWinner a b c < 3 := by
          simp only [BatailleN19Dag.roundWinner]; split; omega; split; omega; omega
        have hmod : (0 + (t + 1)) % 3 = (t + 1) % 3 := by omega
        rw [hmod] at hu_ph
        have ⟨hw_eq, hu_eq⟩ := huniq (BatailleN19Dag.roundWinner a b c) hwlt u hrel hu_ph
        subst hu_eq
        exact ⟨a, b, c, pa, pb, pc, rfl, hab, hac, hbc, hw_eq, hu⟩

/-- Helper: no infinite strictly decreasing `Nat` sequence exists. -/
private theorem no_infinite_descent (g : Nat → Nat) (h : ∀ k, g (k + 1) < g k) : False := by
  have hle : ∀ k, g k + k ≤ g 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := h k; omega
  have := hle (g 0 + 1)
  omega

/-- Decidable uniqueness checks for the 6-round forced winner cycles at `n = 16` and `n = 17`. -/
private def checkForcedStep (alive : List BatailleN19Dag.Vec6) (v v' : BatailleN19Dag.Vec6)
    (nextPh w0 : Nat) : Bool :=
  [0, 1, 2].all fun w =>
    match BatailleN19Dag.relaxedStep v w with
    | none => true
    | some u =>
      if (BatailleN19Dag.getPhase (BatailleN19Dag.phasesOf alive) nextPh).contains u then
        w == w0 && u == v'
      else true

private theorem checkForcedStep_sound {alive v v' nextPh w0}
    (h : checkForcedStep alive v v' nextPh w0 = true) :
    ∀ w, w < 3 → ∀ u, BatailleN19Dag.relaxedStep v w = some u →
      (BatailleN19Dag.getPhase (BatailleN19Dag.phasesOf alive) nextPh).contains u = true →
      w = w0 ∧ u = v' := by
  intro w hw u hrel hph
  simp only [checkForcedStep, List.all_eq_true] at h
  have hw_mem : w ∈ ([0, 1, 2] : List Nat) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hw' := h w hw_mem
  rw [hrel] at hw'
  simp only [hph, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hw'
  exact hw'

private theorem core16_min3 : BatailleN19Dag.PhasesMin3 (BatailleN19Dag.phasesOf core16) = true := by decide
private theorem core16_f0 : checkForcedStep core16 (4, 6, 6, 1, 0, 3) (3, 8, 5, 0, 5, 2) 1 1 = true := by decide
private theorem core16_f1 : checkForcedStep core16 (3, 8, 5, 0, 5, 2) (5, 7, 4, 2, 4, 1) 2 0 = true := by decide
private theorem core16_f2 : checkForcedStep core16 (5, 7, 4, 2, 4, 1) (4, 6, 6, 1, 3, 0) 0 2 = true := by decide
private theorem core16_f3 : checkForcedStep core16 (4, 6, 6, 1, 3, 0) (3, 5, 8, 0, 2, 5) 1 2 = true := by decide
private theorem core16_f4 : checkForcedStep core16 (3, 5, 8, 0, 2, 5) (5, 4, 7, 2, 1, 4) 2 0 = true := by decide
private theorem core16_f5 : checkForcedStep core16 (5, 4, 7, 2, 1, 4) (4, 6, 6, 1, 0, 3) 0 1 = true := by decide

private theorem core17_min3 : BatailleN19Dag.PhasesMin3 (BatailleN19Dag.phasesOf core17) = true := by decide
private theorem core17_f0 : checkForcedStep core17 (5, 6, 6, 2, 0, 3) (4, 8, 5, 1, 5, 2) 1 1 = true := by decide
private theorem core17_f1 : checkForcedStep core17 (4, 8, 5, 1, 5, 2) (3, 7, 7, 0, 4, 1) 2 2 = true := by decide
private theorem core17_f2 : checkForcedStep core17 (3, 7, 7, 0, 4, 1) (5, 6, 6, 2, 3, 0) 0 0 = true := by decide
private theorem core17_f3 : checkForcedStep core17 (5, 6, 6, 2, 3, 0) (4, 5, 8, 1, 2, 5) 1 2 = true := by decide
private theorem core17_f4 : checkForcedStep core17 (4, 5, 8, 1, 2, 5) (3, 7, 7, 0, 1, 4) 2 1 = true := by decide
private theorem core17_f5 : checkForcedStep core17 (3, 7, 7, 0, 1, 4) (5, 6, 6, 2, 0, 3) 0 0 = true := by decide

/-- Helper: effect on pile C when player `w` wins a round. -/
private theorem pileC_after_win {a b c : Nat} {pa pb pc : List Nat} {s' : BatailleN19Dag.State}
    (hstep : BatailleN19Dag.roundStep (a :: pa, b :: pb, c :: pc) = some s')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (BatailleN19Dag.roundWinner a b c = 0 → s'.2.2 = pc) ∧
    (BatailleN19Dag.roundWinner a b c = 1 → s'.2.2 = pc) ∧
    (BatailleN19Dag.roundWinner a b c = 2 →
      ∃ x y, x < c ∧ y < x ∧ s'.2.2 = pc ++ [c, x, y]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    simp only [BatailleN19Dag.roundStep, hw, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    rw [← hstep]
  · intro hw
    simp only [BatailleN19Dag.roundStep, hw, show (1 == 0) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    rw [← hstep]
  · intro hw
    simp only [BatailleN19Dag.roundStep, hw, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    have hspec := BatailleN19Dag.sortDesc3_eq_winner hab hac hbc c a b (Or.inr (Or.inr ⟨hw, rfl, rfl, rfl⟩))
    rw [← hstep]
    by_cases hba : b < a
    · exact ⟨a, b, hspec.1, hba, by simp [hspec.2.2, hba]⟩
    · exact ⟨b, a, hspec.2.1, by omega, by simp [hspec.2.2, hba]⟩

theorem no_infinite_game_16 : ∀ s : State, IsPartitionOfDeck 16 s → ¬ ActiveForever s := by
  intro s hdeck hact
  obtain ⟨M, f, hr, hdist⟩ := core_exists_phaseRun (Or.inl rfl) rfl hdeck hact
  rw [core16_eq] at hr
  -- Normalize so `f 0` has vector `(4, 6, 6, 1, 0, 3)` (using `swapBC` if at `(4, 6, 6, 1, 3, 0)`)
  have hnorm : ∃ M' f',
      BatailleN19Dag.PhaseRun (BatailleN19Dag.phasesOf core16) M' 0 f' ∧
      (∀ t, ((f' t).1 ++ (f' t).2.1 ++ (f' t).2.2).Nodup) ∧
      BatailleN19Dag.StateHasVec (f' 0) M' (4, 6, 6, 1, 0, 3) := by
    obtain ⟨v0, hv0, hph0⟩ := hr.hvec 0
    simp only [Nat.add_zero, Nat.zero_mod, BatailleN19Dag.getPhase, beq_self_eq_true, ↓reduceIte] at hph0
    have hv0_mem : v0 ∈ core16 := BatailleN19Dag.phasesOf_phase0_sub hph0
    simp only [core16, List.mem_cons, List.not_mem_nil, or_false] at hv0_mem
    rcases hv0_mem with rfl | rfl
    · exact ⟨M, f, hr, hdist, hv0⟩
    · have hal3 : ∀ u ∈ core16, BatailleN19Dag.Vec6Min3 u = true := by decide
      have hsym : ∀ u ∈ core16, BatailleN19Dag.swapBC u ∈ core16 := by decide
      have hr_sw := hr.swapBC hal3 hsym hdist
      have hdist_sw : ∀ t, ((BatailleN19Dag.swapBCState (f t)).1 ++ (BatailleN19Dag.swapBCState (f t)).2.1 ++
          (BatailleN19Dag.swapBCState (f t)).2.2).Nodup := by
        intro t; have hnd := hdist t
        simp only [BatailleN19Dag.swapBCState, List.nodup_append] at hnd ⊢
        rcases hnd with ⟨⟨h0, h1, h01⟩, h2, h012⟩
        refine ⟨⟨h0, h2, fun x hx y hy => h012 x (List.mem_append_left _ hx) y hy⟩, h1, ?_⟩
        intro x hx y hy; rcases List.mem_append.mp hx with hx0 | hx2
        · exact h01 x hx0 y hy
        · exact fun heq => h012 y (List.mem_append_right _ hy) x hx2 heq.symm
      have hv_sw : BatailleN19Dag.StateHasVec (BatailleN19Dag.swapBCState (f 0)) (M.1, M.2.2, M.2.1) (4, 6, 6, 1, 0, 3) := by
        rcases hv0 with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h3, h2, h4, h6, h5⟩
      exact ⟨(M.1, M.2.2, M.2.1), fun t => BatailleN19Dag.swapBCState (f t), hr_sw, hdist_sw, hv_sw⟩
  obtain ⟨M', f', hr', hdist', hv0'⟩ := hnorm
  -- 6-round strict descent on `(f' (6 * k)).2.2.getD 2 0`
  have hstep6 : ∀ k, BatailleN19Dag.StateHasVec (f' (6 * k)) M' (4, 6, 6, 1, 0, 3) →
      BatailleN19Dag.StateHasVec (f' (6 * (k + 1))) M' (4, 6, 6, 1, 0, 3) ∧
      (f' (6 * (k + 1))).2.2.getD 2 0 < (f' (6 * k)).2.2.getD 2 0 := by
    intro k hvk
    have h0 := forced_winner_step hr' core16_min3 hdist' (6 * k) 1 hvk (by
      have hm : (6 * k + 1) % 3 = 1 := by omega
      rw [hm]; exact checkForcedStep_sound core16_f0)
    obtain ⟨a0, b0, c0, pa0, pb0, pc0, hf0, hab0, hac0, hbc0, hw0, hv1⟩ := h0
    have h1 := forced_winner_step hr' core16_min3 hdist' (6 * k + 1) 0 hv1 (by
      have hm : (6 * k + 1 + 1) % 3 = 2 := by omega
      rw [hm]; exact checkForcedStep_sound core16_f1)
    obtain ⟨a1, b1, c1, pa1, pb1, pc1, hf1, hab1, hac1, hbc1, hw1, hv2⟩ := h1
    have h2 := forced_winner_step hr' core16_min3 hdist' (6 * k + 2) 2 hv2 (by
      have hm : (6 * k + 2 + 1) % 3 = 0 := by omega
      rw [hm]; exact checkForcedStep_sound core16_f2)
    obtain ⟨a2, b2, c2, pa2, pb2, pc2, hf2, hab2, hac2, hbc2, hw2, hv3⟩ := h2
    have h3 := forced_winner_step hr' core16_min3 hdist' (6 * k + 3) 2 hv3 (by
      have hm : (6 * k + 3 + 1) % 3 = 1 := by omega
      rw [hm]; exact checkForcedStep_sound core16_f3)
    obtain ⟨a3, b3, c3, pa3, pb3, pc3, hf3, hab3, hac3, hbc3, hw3, hv4⟩ := h3
    have h4 := forced_winner_step hr' core16_min3 hdist' (6 * k + 4) 0 hv4 (by
      have hm : (6 * k + 4 + 1) % 3 = 2 := by omega
      rw [hm]; exact checkForcedStep_sound core16_f4)
    obtain ⟨a4, b4, c4, pa4, pb4, pc4, hf4, hab4, hac4, hbc4, hw4, hv5⟩ := h4
    have h5 := forced_winner_step hr' core16_min3 hdist' (6 * k + 5) 1 hv5 (by
      have hm : (6 * k + 5 + 1) % 3 = 0 := by omega
      rw [hm]; exact checkForcedStep_sound core16_f5)
    obtain ⟨a5, b5, c5, pa5, pb5, pc5, hf5, hab5, hac5, hbc5, hw5, hv6⟩ := h5
    have h6eq : 6 * (k + 1) = 6 * k + 5 + 1 := by omega
    rw [h6eq]
    refine ⟨hv6, ?_⟩
    -- Track pile C through the 6 rounds:
    -- `pc0` has length 5, write `c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: []`
    have hC0 : (f' (6 * k + 1)).2.2 = pc0 :=
      (pileC_after_win (hf0 ▸ hr'.hstep (6 * k)) hab0 hac0 hbc0).2.1 hw0
    have hC1 : (f' (6 * k + 2)).2.2 = pc1 :=
      (pileC_after_win (hf1 ▸ hr'.hstep (6 * k + 1)) hab1 hac1 hbc1).1 hw1
    obtain ⟨x2, y2, hx2, hy2, hC2⟩ :=
      (pileC_after_win (hf2 ▸ hr'.hstep (6 * k + 2)) hab2 hac2 hbc2).2.2 hw2
    obtain ⟨x3, y3, _, _, hC3⟩ :=
      (pileC_after_win (hf3 ▸ hr'.hstep (6 * k + 3)) hab3 hac3 hbc3).2.2 hw3
    have hC4 : (f' (6 * k + 5)).2.2 = pc4 :=
      (pileC_after_win (hf4 ▸ hr'.hstep (6 * k + 4)) hab4 hac4 hbc4).1 hw4
    have hC5 : (f' (6 * k + 5 + 1)).2.2 = pc5 :=
      (pileC_after_win (hf5 ▸ hr'.hstep (6 * k + 5)) hab5 hac5 hbc5).2.1 hw5
    have hlenC : (c0 :: pc0).length = 6 := by have := hvk.2.2.1; rw [hf0] at this; exact this
    -- Unpack the 6 elements of `(f' (6 * k)).2.2`
    rw [hf1] at hC0; rw [hf2] at hC1; rw [hf3] at hC2; rw [hf4] at hC3; rw [hf5] at hC4
    simp only at hC0 hC1 hC2 hC3 hC4
    rcases pc0 with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlenC
    cases hC0; cases hC1; cases hC2; cases hC3; cases hC4
    rw [hC5, hf0]
    simp [List.getD]
    omega
  have hall : ∀ k, BatailleN19Dag.StateHasVec (f' (6 * k)) M' (4, 6, 6, 1, 0, 3) := by
    intro k; induction k with | zero => simpa using hv0' | succ k ih => exact (hstep6 k ih).1
  exact no_infinite_descent (fun k => (f' (6 * k)).2.2.getD 2 0) (fun k => (hstep6 k (hall k)).2)

theorem no_infinite_game_17 : ∀ s : State, IsPartitionOfDeck 17 s → ¬ ActiveForever s := by
  intro s hdeck hact
  obtain ⟨M, f, hr, hdist⟩ := core_exists_phaseRun (Or.inr rfl) rfl hdeck hact
  rw [core17_eq] at hr
  have hnorm : ∃ M' f',
      BatailleN19Dag.PhaseRun (BatailleN19Dag.phasesOf core17) M' 0 f' ∧
      (∀ t, ((f' t).1 ++ (f' t).2.1 ++ (f' t).2.2).Nodup) ∧
      BatailleN19Dag.StateHasVec (f' 0) M' (5, 6, 6, 2, 0, 3) := by
    obtain ⟨v0, hv0, hph0⟩ := hr.hvec 0
    simp only [Nat.add_zero, Nat.zero_mod, BatailleN19Dag.getPhase, beq_self_eq_true, ↓reduceIte] at hph0
    have hv0_mem : v0 ∈ core17 := BatailleN19Dag.phasesOf_phase0_sub hph0
    simp only [core17, List.mem_cons, List.not_mem_nil, or_false] at hv0_mem
    rcases hv0_mem with rfl | rfl
    · exact ⟨M, f, hr, hdist, hv0⟩
    · have hal3 : ∀ u ∈ core17, BatailleN19Dag.Vec6Min3 u = true := by decide
      have hsym : ∀ u ∈ core17, BatailleN19Dag.swapBC u ∈ core17 := by decide
      have hr_sw := hr.swapBC hal3 hsym hdist
      have hdist_sw : ∀ t, ((BatailleN19Dag.swapBCState (f t)).1 ++ (BatailleN19Dag.swapBCState (f t)).2.1 ++
          (BatailleN19Dag.swapBCState (f t)).2.2).Nodup := by
        intro t; have hnd := hdist t
        simp only [BatailleN19Dag.swapBCState, List.nodup_append] at hnd ⊢
        rcases hnd with ⟨⟨h0, h1, h01⟩, h2, h012⟩
        refine ⟨⟨h0, h2, fun x hx y hy => h012 x (List.mem_append_left _ hx) y hy⟩, h1, ?_⟩
        intro x hx y hy; rcases List.mem_append.mp hx with hx0 | hx2
        · exact h01 x hx0 y hy
        · exact fun heq => h012 y (List.mem_append_right _ hy) x hx2 heq.symm
      have hv_sw : BatailleN19Dag.StateHasVec (BatailleN19Dag.swapBCState (f 0)) (M.1, M.2.2, M.2.1) (5, 6, 6, 2, 0, 3) := by
        rcases hv0 with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h3, h2, h4, h6, h5⟩
      exact ⟨(M.1, M.2.2, M.2.1), fun t => BatailleN19Dag.swapBCState (f t), hr_sw, hdist_sw, hv_sw⟩
  obtain ⟨M', f', hr', hdist', hv0'⟩ := hnorm
  -- 6-round strict descent on `(f' (6 * k)).2.2.getD 1 0`
  have hstep6 : ∀ k, BatailleN19Dag.StateHasVec (f' (6 * k)) M' (5, 6, 6, 2, 0, 3) →
      BatailleN19Dag.StateHasVec (f' (6 * (k + 1))) M' (5, 6, 6, 2, 0, 3) ∧
      (f' (6 * (k + 1))).2.2.getD 1 0 < (f' (6 * k)).2.2.getD 1 0 := by
    intro k hvk
    have h0 := forced_winner_step hr' core17_min3 hdist' (6 * k) 1 hvk (by
      have hm : (6 * k + 1) % 3 = 1 := by omega
      rw [hm]; exact checkForcedStep_sound core17_f0)
    obtain ⟨a0, b0, c0, pa0, pb0, pc0, hf0, hab0, hac0, hbc0, hw0, hv1⟩ := h0
    have h1 := forced_winner_step hr' core17_min3 hdist' (6 * k + 1) 2 hv1 (by
      have hm : (6 * k + 1 + 1) % 3 = 2 := by omega
      rw [hm]; exact checkForcedStep_sound core17_f1)
    obtain ⟨a1, b1, c1, pa1, pb1, pc1, hf1, hab1, hac1, hbc1, hw1, hv2⟩ := h1
    have h2 := forced_winner_step hr' core17_min3 hdist' (6 * k + 2) 0 hv2 (by
      have hm : (6 * k + 2 + 1) % 3 = 0 := by omega
      rw [hm]; exact checkForcedStep_sound core17_f2)
    obtain ⟨a2, b2, c2, pa2, pb2, pc2, hf2, hab2, hac2, hbc2, hw2, hv3⟩ := h2
    have h3 := forced_winner_step hr' core17_min3 hdist' (6 * k + 3) 2 hv3 (by
      have hm : (6 * k + 3 + 1) % 3 = 1 := by omega
      rw [hm]; exact checkForcedStep_sound core17_f3)
    obtain ⟨a3, b3, c3, pa3, pb3, pc3, hf3, hab3, hac3, hbc3, hw3, hv4⟩ := h3
    have h4 := forced_winner_step hr' core17_min3 hdist' (6 * k + 4) 1 hv4 (by
      have hm : (6 * k + 4 + 1) % 3 = 2 := by omega
      rw [hm]; exact checkForcedStep_sound core17_f4)
    obtain ⟨a4, b4, c4, pa4, pb4, pc4, hf4, hab4, hac4, hbc4, hw4, hv5⟩ := h4
    have h5 := forced_winner_step hr' core17_min3 hdist' (6 * k + 5) 0 hv5 (by
      have hm : (6 * k + 5 + 1) % 3 = 0 := by omega
      rw [hm]; exact checkForcedStep_sound core17_f5)
    obtain ⟨a5, b5, c5, pa5, pb5, pc5, hf5, hab5, hac5, hbc5, hw5, hv6⟩ := h5
    have h6eq : 6 * (k + 1) = 6 * k + 5 + 1 := by omega
    rw [h6eq]
    refine ⟨hv6, ?_⟩
    have hC0 : (f' (6 * k + 1)).2.2 = pc0 :=
      (pileC_after_win (hf0 ▸ hr'.hstep (6 * k)) hab0 hac0 hbc0).2.1 hw0
    obtain ⟨x1, y1, hx1, _, hC1⟩ :=
      (pileC_after_win (hf1 ▸ hr'.hstep (6 * k + 1)) hab1 hac1 hbc1).2.2 hw1
    have hC2 : (f' (6 * k + 3)).2.2 = pc2 :=
      (pileC_after_win (hf2 ▸ hr'.hstep (6 * k + 2)) hab2 hac2 hbc2).1 hw2
    obtain ⟨x3, y3, _, _, hC3⟩ :=
      (pileC_after_win (hf3 ▸ hr'.hstep (6 * k + 3)) hab3 hac3 hbc3).2.2 hw3
    have hC4 : (f' (6 * k + 5)).2.2 = pc4 :=
      (pileC_after_win (hf4 ▸ hr'.hstep (6 * k + 4)) hab4 hac4 hbc4).2.1 hw4
    have hC5 : (f' (6 * k + 5 + 1)).2.2 = pc5 :=
      (pileC_after_win (hf5 ▸ hr'.hstep (6 * k + 5)) hab5 hac5 hbc5).1 hw5
    have hlenC : (c0 :: pc0).length = 6 := by have := hvk.2.2.1; rw [hf0] at this; exact this
    rw [hf1] at hC0; rw [hf2] at hC1; rw [hf3] at hC2; rw [hf4] at hC3; rw [hf5] at hC4
    simp only at hC0 hC1 hC2 hC3 hC4
    rcases pc0 with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlenC
    cases hC0; cases hC1; cases hC2; cases hC3; cases hC4
    rw [hC5, hf0]
    simp [List.getD]
    omega
  have hall : ∀ k, BatailleN19Dag.StateHasVec (f' (6 * k)) M' (5, 6, 6, 2, 0, 3) := by
    intro k; induction k with | zero => simpa using hv0' | succ k ih => exact (hstep6 k ih).1
  exact no_infinite_descent (fun k => (f' (6 * k)).2.2.getD 1 0) (fun k => (hstep6 k (hall k)).2)

/-! ### Part 4: Headline Theorems (`N_min = 20` for round-robin deals & free exclusion `3 ∤ n < 20`) -/

/-- No initial partition of `n < 20` cards with `3 ∤ n` admits an all-active infinite game
    (covering `n ∈ {1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19}`). -/
theorem no_infinite_game_non_mult3_lt_20 :
    ∀ n < 20, n % 3 ≠ 0 → ∀ s : State, IsPartitionOfDeck n s → ¬ ActiveForever s := by
  intro n hlt h3 s hdeck
  by_cases h11 : n ≤ 11
  · exact no_infinite_game_le_11 n h11 s hdeck
  · have hcases : n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact no_infinite_game_13 s hdeck
    · exact no_infinite_game_14 s hdeck
    · exact no_infinite_game_16 s hdeck
    · exact no_infinite_game_17 s hdeck
    · exact no_infinite_game_19 s hdeck

/-- **Main Theorem (`N_min = 20` lower bound)**: No round-robin deal of `n < 20` cards admits
    an infinite game of deterministic three-player War with all three players active forever.
    Combined with `witness20_infinite`, the exact minimum balanced deck size is `n = 20`. -/
theorem no_infinite_round_robin_lt_20 :
    ∀ n < 20, ∀ cards : List Nat, IsDeck n cards → ¬ ActiveForever (deal cards) := by
  intro n hlt cards hd
  by_cases h3 : n % 3 = 0
  · exact no_infinite_round_robin_mult3_lt_24 h3 (by omega) hd
  · exact no_infinite_game_non_mult3_lt_20 n hlt h3 (deal cards) (deal_isPartitionOfDeck hd)

#print axioms witness20_infinite
#print axioms witness12_infinite
#print axioms no_infinite_game_le_11
#print axioms no_infinite_game_19
#print axioms no_infinite_game_non_mult3_lt_20
#print axioms no_infinite_round_robin_lt_20

end ThreePlayerWar
