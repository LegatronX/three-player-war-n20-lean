module

@[expose] public section

/-!
# Proof of infinite games of deterministic three-player War

Pure-kernel Lean 4 (`v4.35.0-rc2`, Lean core only, 0 `sorry`, no `native_decide`)
proof of `witness20_infinite`, `witness12_infinite`, and `no_infinite_game_le_11`.
-/

namespace ThreePlayerWar

structure State where
  pA : List Nat
  pB : List Nat
  pC : List Nat
  deriving DecidableEq, Repr

def sort3Desc (a b c : Nat) : List Nat :=
  if a ≥ b then
    if b ≥ c then [a, b, c]
    else if a ≥ c then [a, c, b]
    else [c, a, b]
  else
    if a ≥ c then [b, a, c]
    else if b ≥ c then [b, c, a]
    else [c, b, a]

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

def stepN : Nat → State → Option State
  | 0, s => some s
  | k + 1, s =>
    match step s with
    | none => none
    | some s' => stepN k s'

def dealAux : List Nat → Nat → List Nat → List Nat → List Nat → State
  | [], _, a, b, c => ⟨a.reverse, b.reverse, c.reverse⟩
  | x :: xs, i, a, b, c =>
    match i % 3 with
    | 0 => dealAux xs (i + 1) (x :: a) b c
    | 1 => dealAux xs (i + 1) a (x :: b) c
    | _ => dealAux xs (i + 1) a b (x :: c)

def deal (cards : List Nat) : State :=
  dealAux cards 0 [] [] []

def IsDeck (n : Nat) (cards : List Nat) : Prop :=
  cards.length = n ∧ cards.Nodup ∧ ∀ c ∈ cards, 1 ≤ c ∧ c ≤ n

def IsPartitionOfDeck (n : Nat) (s : State) : Prop :=
  IsDeck n (s.pA ++ s.pB ++ s.pC)

def ActiveForever (s : State) : Prop :=
  ∀ k : Nat, ∃ s', stepN k s = some s' ∧ s'.pA ≠ [] ∧ s'.pB ≠ [] ∧ s'.pC ≠ []

def witness20 : List Nat :=
  [1, 14, 9, 19, 16, 8, 7, 2, 20, 15, 18, 12, 17, 6, 5, 11, 13, 3, 4, 10]

def witness12 : State :=
  ⟨[12, 9, 5], [8, 4, 11, 7, 3], [2, 10, 6, 1]⟩

/-! ### Part 1: Basic properties of `stepN` and periodic orbits -/

private theorem stepN_add (j k : Nat) (s : State) :
    stepN (j + k) s = (stepN j s).bind (stepN k) := by
  induction j generalizing s with
  | zero => simp [stepN]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [stepN]
    cases step s with
    | none => rfl
    | some s' => exact ih s'

private theorem stepN_mul_period (p : Nat) (s : State) (h : stepN p s = some s) :
    ∀ m, stepN (p * m) s = some s := by
  intro m
  induction m with
  | zero => simp [stepN]
  | succ m ih =>
    rw [Nat.mul_succ, stepN_add, ih]
    exact h

private theorem activeForever_of_cycle (pre per : Nat) (hper : 0 < per) (s s0 : State)
    (hpre : stepN pre s = some s0)
    (hcyc : stepN per s0 = some s0)
    (hpre_act : ∀ k < pre, ∃ s', stepN k s = some s' ∧ s'.pA ≠ [] ∧ s'.pB ≠ [] ∧ s'.pC ≠ [])
    (hcyc_act : ∀ k < per, ∃ s', stepN k s0 = some s' ∧ s'.pA ≠ [] ∧ s'.pB ≠ [] ∧ s'.pC ≠ []) :
    ActiveForever s := by
  intro k
  by_cases hk : k < pre
  · exact hpre_act k hk
  · have hge : pre ≤ k := Nat.le_of_not_lt hk
    have hdm := Nat.div_add_mod (k - pre) per
    have hdiv : k = pre + (per * ((k - pre) / per) + (k - pre) % per) := by omega
    have hr : (k - pre) % per < per := Nat.mod_lt _ hper
    obtain ⟨s', hs', ha, hb, hc⟩ := hcyc_act ((k - pre) % per) hr
    refine ⟨s', ?_, ha, hb, hc⟩
    rw [hdiv, stepN_add, hpre]
    simp only [Option.bind]
    rw [stepN_add, stepN_mul_period per s0 hcyc ((k - pre) / per)]
    exact hs'

private def stateNonEmpty (s : State) : Bool :=
  !s.pA.isEmpty && !s.pB.isEmpty && !s.pC.isEmpty

private def checkActiveRange (s : State) : Nat → Bool
  | 0 => true
  | k + 1 =>
    match stepN k s with
    | some s' => stateNonEmpty s' && checkActiveRange s k
    | none => false

private theorem checkActiveRange_sound (s : State) (n : Nat) (h : checkActiveRange s n = true) :
    ∀ k < n, ∃ s', stepN k s = some s' ∧ s'.pA ≠ [] ∧ s'.pB ≠ [] ∧ s'.pC ≠ [] := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [checkActiveRange] at h
    cases hst : stepN n s with
    | none => rw [hst] at h; contradiction
    | some s' =>
      rw [hst] at h
      simp only [Bool.and_eq_true] at h
      intro k hk
      by_cases hkn : k = n
      · subst hkn
        have hne := h.1
        simp [stateNonEmpty] at hne
        exact ⟨s', hst, hne.1.1, hne.1.2, hne.2⟩
      · exact ih h.2 k (by omega)

private def checkNoReturn (s : State) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => (stepN k s != some s) && checkNoReturn s k

private theorem checkNoReturn_sound (s : State) (n : Nat) (h : checkNoReturn s n = true) :
    ∀ k, 0 < k → k < n → stepN k s ≠ some s := by
  induction n with
  | zero => intro k _ hk; omega
  | succ n ih =>
    cases n with
    | zero => intro k hk1 hk2; omega
    | succ m =>
      simp only [checkNoReturn, Bool.and_eq_true, bne_iff_ne] at h
      intro k hk1 hk2
      by_cases hkm : k = m + 1
      · subst hkm; exact h.1
      · exact ih h.2 k hk1 (by omega)

/-! ### Part 2: Proof of `witness20_infinite` and `witness12_infinite` -/

private def s4_20 : State :=
  ⟨[17, 11, 4, 19, 16, 8], [6, 13, 10, 14, 9, 1, 18, 15, 12], [5, 3, 20, 7, 2]⟩

private def s5_20 : State :=
  ⟨[11, 4, 19, 16, 8, 17, 6, 5], [13, 10, 14, 9, 1, 18, 15, 12], [3, 20, 7, 2]⟩

private def s184_20 : State :=
  ⟨[15, 11, 4, 19, 16, 8, 17, 6, 5], [18, 13, 10, 14, 9, 1], [12, 3, 20, 7, 2]⟩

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
  have hdeck : IsDeck 20 witness20 := ⟨by decide, by decide, by decide⟩
  have hs4 : stepN 4 (deal witness20) = some s4_20 := by decide
  have hs5 : stepN 5 (deal witness20) = some s5_20 := by decide
  have hs184 : stepN 184 (deal witness20) = some s184_20 := by decide
  have hne : s4_20 ≠ s184_20 := by decide
  have hcyc : stepN 180 s5_20 = some s5_20 := by decide
  have hpre_act : checkActiveRange (deal witness20) 5 = true := by decide
  have hcyc_act : checkActiveRange s5_20 180 = true := by decide
  have hmin : checkNoReturn s5_20 180 = true := by decide
  refine ⟨hdeck, ?_, s4_20, s5_20, s184_20, hs4, hs5, hs184, hne, hcyc,
    checkNoReturn_sound s5_20 180 hmin⟩
  exact activeForever_of_cycle 5 180 (by omega) (deal witness20) s5_20 hs5 hcyc
    (checkActiveRange_sound _ 5 hpre_act) (checkActiveRange_sound _ 180 hcyc_act)

theorem witness12_infinite :
    IsPartitionOfDeck 12 witness12 ∧
    ActiveForever witness12 ∧
    stepN 60 witness12 = some witness12 ∧
    (∀ k, 0 < k → k < 60 → stepN k witness12 ≠ some witness12) := by
  have hdeck : IsPartitionOfDeck 12 witness12 := ⟨by decide, by decide, by decide⟩
  have hcyc : stepN 60 witness12 = some witness12 := by decide
  have hcyc_act : checkActiveRange witness12 60 = true := by decide
  have hmin : checkNoReturn witness12 60 = true := by decide
  refine ⟨hdeck, ?_, hcyc, checkNoReturn_sound witness12 60 hmin⟩
  exact activeForever_of_cycle 0 60 (by omega) witness12 witness12 rfl hcyc
    (fun _ hk => by omega) (checkActiveRange_sound _ 60 hcyc_act)

/-! ### Part 3: Lower bound `no_infinite_game_le_11` (Lemmas 2–3 + pigeonhole) -/

private theorem sort3Desc_len (a b c : Nat) : (sort3Desc a b c).length = 3 := by
  unfold sort3Desc
  by_cases h1 : a ≥ b <;> simp [h1]
  · by_cases h2 : b ≥ c <;> simp [h2]
    by_cases h3 : a ≥ c <;> simp [h3]
  · by_cases h2 : a ≥ c <;> simp [h2]
    by_cases h3 : b ≥ c <;> simp [h3]

private theorem mem_sort3Desc (a b c x : Nat) :
    x ∈ sort3Desc a b c ↔ x = a ∨ x = b ∨ x = c := by
  unfold sort3Desc
  by_cases h1 : a ≥ b <;> simp [h1]
  · by_cases h2 : b ≥ c <;> simp [h2]
    by_cases h3 : a ≥ c <;> simp [h3, or_comm, or_left_comm]
  · by_cases h2 : a ≥ c <;> simp [h2, or_comm, or_left_comm]
    by_cases h3 : b ≥ c <;> simp [h3, or_comm, or_left_comm]

private theorem sort3Desc_nodup {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sort3Desc a b c).Nodup := by
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hcb := Ne.symm hbc
  unfold sort3Desc
  by_cases h1 : a ≥ b <;> simp [h1]
  · by_cases h2 : b ≥ c <;> simp [h2, hab, hac, hbc]
    by_cases h3 : a ≥ c <;> simp [h3, hab, hac, hbc, hba, hca, hcb]
  · by_cases h2 : a ≥ c <;> simp [h2, hab, hac, hbc, hba, hca, hcb]
    by_cases h3 : b ≥ c <;> simp [h3, hab, hac, hbc, hba, hca, hcb]

private theorem sort3Desc_head_of_max {a b c : Nat} (hab : a ≥ b) (hac : a ≥ c) :
    ∃ y z, sort3Desc a b c = [a, y, z] := by
  unfold sort3Desc
  simp only [hab, ↓reduceIte]
  by_cases hbc : b ≥ c
  · simp only [hbc, ↓reduceIte]; exact ⟨b, c, rfl⟩
  · simp only [hbc, ↓reduceIte, hac]; exact ⟨c, b, rfl⟩

private theorem sort3Desc_head_of_max_b {a b c : Nat} (hba : b > a) (hbc : b ≥ c) :
    ∃ y z, sort3Desc a b c = [b, y, z] := by
  unfold sort3Desc
  have h1 : ¬ (a ≥ b) := by omega
  simp only [h1, ↓reduceIte]
  by_cases hac : a ≥ c
  · simp only [hac, ↓reduceIte]; exact ⟨a, c, rfl⟩
  · simp only [hac, ↓reduceIte, hbc]; exact ⟨c, a, rfl⟩

private theorem sort3Desc_head_of_max_c {a b c : Nat} (hca : c > a) (hcb : c > b) :
    ∃ y z, sort3Desc a b c = [c, y, z] := by
  unfold sort3Desc
  have h1 : ¬ (b ≥ c) := by omega
  have h2 : ¬ (a ≥ c) := by omega
  by_cases hab : a ≥ b
  · simp only [hab, ↓reduceIte, h1, h2]; exact ⟨a, b, rfl⟩
  · simp only [hab, ↓reduceIte, h1, h2]; exact ⟨b, a, rfl⟩

private theorem nodup_append_iff {α : Type} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx1 hx2 => h3 x hx1 x hx2 rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx1 y hx2 hxy => h3 x hx1 (hxy ▸ hx2)⟩

private theorem step_preserves_deck {n : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : step s = some s') :
    IsPartitionOfDeck n s' := by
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
          obtain ⟨hlen, hnd, hbound⟩ := hdeck
          simp only at hlen hnd hbound
          have hnd1 : (a :: ra).Nodup ∧ (b :: rb).Nodup ∧ (c :: rc).Nodup ∧
              (∀ x ∈ a :: ra, x ∉ b :: rb) ∧ (∀ x ∈ a :: ra, x ∉ c :: rc) ∧
              (∀ x ∈ b :: rb, x ∉ c :: rc) := by
            rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd
            obtain ⟨h1, ⟨h2, h3, h23⟩, h123⟩ := hnd
            refine ⟨h1, h2, h3, fun x hx hxb => h123 x hx (List.mem_append_left _ hxb),
              fun x hx hxc => h123 x hx (List.mem_append_right _ hxc), h23⟩
          obtain ⟨hndA, hndB, hndC, hAB, hAC, hBC⟩ := hnd1
          rw [List.nodup_cons] at hndA hndB hndC
          have hab : a ≠ b := fun h => hAB a (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
          have hac : a ≠ c := fun h => hAC a (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
          have hbc : b ≠ c := fun h => hBC b (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
          have htr_nd : (sort3Desc a b c).Nodup := sort3Desc_nodup hab hac hbc
          have htr_len : (sort3Desc a b c).length = 3 := sort3Desc_len a b c
          have htr_not_ra : ∀ x ∈ ra, x ∉ sort3Desc a b c := by
            intro x hx hxt; rw [mem_sort3Desc] at hxt
            rcases hxt with rfl | rfl | rfl
            · exact hndA.1 hx
            · exact hAB x (List.mem_cons_of_mem _ hx) (List.mem_cons_self ..)
            · exact hAC x (List.mem_cons_of_mem _ hx) (List.mem_cons_self ..)
          have htr_not_rb : ∀ x ∈ rb, x ∉ sort3Desc a b c := by
            intro x hx hxt; rw [mem_sort3Desc] at hxt
            rcases hxt with rfl | rfl | rfl
            · exact hAB x (List.mem_cons_self ..) (List.mem_cons_of_mem _ hx)
            · exact hndB.1 hx
            · exact hBC x (List.mem_cons_of_mem _ hx) (List.mem_cons_self ..)
          have htr_not_rc : ∀ x ∈ rc, x ∉ sort3Desc a b c := by
            intro x hx hxt; rw [mem_sort3Desc] at hxt
            rcases hxt with rfl | rfl | rfl
            · exact hAC x (List.mem_cons_self ..) (List.mem_cons_of_mem _ hx)
            · exact hBC x (List.mem_cons_self ..) (List.mem_cons_of_mem _ hx)
            · exact hndC.1 hx
          have hbound_tr : ∀ x ∈ sort3Desc a b c, 1 ≤ x ∧ x ≤ n := by
            intro x hx; rw [mem_sort3Desc] at hx
            rcases hx with rfl | rfl | rfl
            · exact hbound x (by simp)
            · exact hbound x (by simp)
            · exact hbound x (by simp)
          simp only [step] at hstep
          by_cases hAwin : a ≥ b ∧ a ≥ c
          · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons, htr_len] at hlen ⊢; omega
            · simp only
              rw [List.append_assoc, nodup_append_iff, nodup_append_iff, nodup_append_iff]
              refine ⟨⟨hndA.2, htr_nd, htr_not_ra⟩, ⟨hndB.2, hndC.2, fun x hx1 hx2 =>
                hBC x (List.mem_cons_of_mem _ hx1) (List.mem_cons_of_mem _ hx2)⟩, ?_⟩
              intro x hx1 hx2
              rw [List.mem_append] at hx1 hx2
              rcases hx1 with hxa | hxt
              · rcases hx2 with hxb | hxc
                · exact hAB x (List.mem_cons_of_mem _ hxa) (List.mem_cons_of_mem _ hxb)
                · exact hAC x (List.mem_cons_of_mem _ hxa) (List.mem_cons_of_mem _ hxc)
              · rcases hx2 with hxb | hxc
                · exact htr_not_rb x hxb hxt
                · exact htr_not_rc x hxc hxt
            · intro x hx
              simp only [List.mem_append] at hx
              rcases hx with ((hxa | hxt) | hxb) | hxc
              · exact hbound x (by simp [hxa])
              · exact hbound_tr x hxt
              · exact hbound x (by simp [hxb])
              · exact hbound x (by simp [hxc])
          · simp only [hAwin, ↓reduceIte] at hstep
            by_cases hBwin : b ≥ a ∧ b ≥ c
            · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              refine ⟨?_, ?_, ?_⟩
              · simp only [List.length_append, List.length_cons, htr_len] at hlen ⊢; omega
              · simp only
                rw [List.append_assoc, nodup_append_iff, nodup_append_iff, nodup_append_iff]
                refine ⟨hndA.2, ⟨⟨hndB.2, htr_nd, htr_not_rb⟩, hndC.2, ?_⟩, ?_⟩
                · intro x hx1 hxc
                  rw [List.mem_append] at hx1
                  rcases hx1 with hxb | hxt
                  · exact hBC x (List.mem_cons_of_mem _ hxb) (List.mem_cons_of_mem _ hxc)
                  · exact htr_not_rc x hxc hxt
                · intro x hxa hx2
                  simp only [List.mem_append] at hx2
                  rcases hx2 with (hxb | hxt) | hxc
                  · exact hAB x (List.mem_cons_of_mem _ hxa) (List.mem_cons_of_mem _ hxb)
                  · exact htr_not_ra x hxa hxt
                  · exact hAC x (List.mem_cons_of_mem _ hxa) (List.mem_cons_of_mem _ hxc)
              · intro x hx
                simp only [List.mem_append] at hx
                rcases hx with (hxa | hxb | hxt) | hxc
                · exact hbound x (by simp [hxa])
                · exact hbound x (by simp [hxb])
                · exact hbound_tr x hxt
                · exact hbound x (by simp [hxc])
            · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              refine ⟨?_, ?_, ?_⟩
              · simp only [List.length_append, List.length_cons, htr_len] at hlen ⊢; omega
              · simp only
                rw [List.append_assoc, nodup_append_iff, nodup_append_iff, nodup_append_iff]
                refine ⟨hndA.2, ⟨hndB.2, ⟨hndC.2, htr_nd, htr_not_rc⟩, ?_⟩, ?_⟩
                · intro x hxb hx2
                  rw [List.mem_append] at hx2
                  rcases hx2 with hxc | hxt
                  · exact hBC x (List.mem_cons_of_mem _ hxb) (List.mem_cons_of_mem _ hxc)
                  · exact htr_not_rb x hxb hxt
                · intro x hxa hx2
                  simp only [List.mem_append] at hx2
                  rcases hx2 with hxb | hxc | hxt
                  · exact hAB x (List.mem_cons_of_mem _ hxa) (List.mem_cons_of_mem _ hxb)
                  · exact hAC x (List.mem_cons_of_mem _ hxa) (List.mem_cons_of_mem _ hxc)
                  · exact htr_not_ra x hxa hxt
              · intro x hx
                simp only [List.mem_append] at hx
                rcases hx with (hxa | hxb) | hxc | hxt
                · exact hbound x (by simp [hxa])
                · exact hbound x (by simp [hxb])
                · exact hbound x (by simp [hxc])
                · exact hbound_tr x hxt

private theorem stepN_preserves_deck {n k : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : stepN k s = some s') :
    IsPartitionOfDeck n s' := by
  induction k generalizing s with
  | zero => cases hstep; exact hdeck
  | succ k ih =>
    simp only [stepN] at hstep
    cases h1 : step s with
    | none => rw [h1] at hstep; contradiction
    | some s1 =>
      rw [h1] at hstep
      exact ih (step_preserves_deck hdeck h1) hstep

/-! #### Pigeonhole principle for bounded `Nat`-valued sequences -/

private theorem pigeonhole_nat :
    ∀ B : Nat, ∀ f : Nat → Nat, (∀ k, f k < B) → ∃ a b, a < b ∧ f a = f b := by
  intro B
  induction B with
  | zero => intro f hf; exact absurd (hf 0) (Nat.not_lt_zero _)
  | succ B ih =>
    intro f hf
    by_cases hhit : ∃ k, f k = B
    · obtain ⟨k0, hk0⟩ := hhit
      by_cases hhit2 : ∃ k, k0 < k ∧ f k = B
      · obtain ⟨k1, hk1, hfk1⟩ := hhit2
        exact ⟨k0, k1, hk1, hk0.trans hfk1.symm⟩
      · have hg : ∀ j, f (k0 + 1 + j) < B := by
          intro j
          have hlt := hf (k0 + 1 + j)
          have hne : f (k0 + 1 + j) ≠ B := fun heq => hhit2 ⟨k0 + 1 + j, by omega, heq⟩
          omega
        obtain ⟨a, b, hab, hfab⟩ := ih (fun j => f (k0 + 1 + j)) hg
        exact ⟨k0 + 1 + a, k0 + 1 + b, by omega, hfab⟩
    · have hf' : ∀ k, f k < B := by
        intro k
        have hlt := hf k
        have hne : f k ≠ B := fun heq => hhit ⟨k, heq⟩
        omega
      exact ih f hf'

/-! #### Injective bounded encoding of `IsPartitionOfDeck n` states into `Nat` -/

private def encList (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x + 1) + base * encList base xs

private theorem encList_lt {base : Nat} (hb : 2 ≤ base) {l : List Nat}
    (h : ∀ x ∈ l, x + 1 < base) : encList base l < base ^ l.length := by
  induction l with
  | nil => simp [encList]
  | cons x xs ih =>
    simp only [encList, List.length_cons, Nat.pow_succ]
    have hx : x + 1 < base := h x (List.mem_cons_self ..)
    have hxs : encList base xs < base ^ xs.length := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h1 : x + 1 + base * encList base xs < base * (encList base xs + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : base * (encList base xs + 1) ≤ base * base ^ xs.length :=
      Nat.mul_le_mul_left base hxs
    rw [Nat.mul_comm (base ^ xs.length) base]
    exact Nat.lt_of_lt_of_le h1 h2

private theorem encList_inj {base : Nat} (hb : 2 ≤ base) {l₁ l₂ : List Nat}
    (h1 : ∀ x ∈ l₁, x + 1 < base) (h2 : ∀ x ∈ l₂, x + 1 < base)
    (heq : encList base l₁ = encList base l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => simp only [encList] at heq; omega
  | cons x xs ih =>
    cases l₂ with
    | nil => simp only [encList] at heq; omega
    | cons y ys =>
      simp only [encList] at heq
      have hx : x + 1 < base := h1 x (List.mem_cons_self ..)
      have hy : y + 1 < base := h2 y (List.mem_cons_self ..)
      have hmod : (x + 1 + base * encList base xs) % base = (y + 1 + base * encList base ys) % base :=
        congrArg (· % base) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
      have hxy : x = y := by omega
      subst hxy
      have hmul : base * encList base xs = base * encList base ys := by omega
      have htail : encList base xs = encList base ys := Nat.eq_of_mul_eq_mul_left (by omega) hmul
      rw [ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
             (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htail]

private def encState (n : Nat) (s : State) : Nat :=
  encList (n + 2) (s.pA ++ [0] ++ s.pB ++ [0] ++ s.pC)

private theorem encState_lt {n : Nat} {s : State} (hdeck : IsPartitionOfDeck n s) :
    encState n s < (n + 2) ^ (n + 2) := by
  unfold encState
  obtain ⟨hlen, _, hbound⟩ := hdeck
  have hlen' : (s.pA ++ [0] ++ s.pB ++ [0] ++ s.pC).length = n + 2 := by
    simp only [List.length_append, List.length_singleton] at hlen ⊢
    omega
  rw [← hlen']
  apply encList_lt (by omega)
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (((ha | rfl) | hb) | rfl) | hc
  · have := (hbound x (by simp [ha])).2; omega
  · omega
  · have := (hbound x (by simp [hb])).2; omega
  · omega
  · have := (hbound x (by simp [hc])).2; omega

private theorem split_by_zero {l₁ l₂ r₁ r₂ : List Nat}
    (h1 : ∀ x ∈ l₁, x ≠ 0) (h2 : ∀ x ∈ l₂, x ≠ 0)
    (heq : l₁ ++ 0 :: r₁ = l₂ ++ 0 :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at heq; exact ⟨rfl, heq⟩
    | cons y ys =>
      simp at heq
      exact absurd heq.1.symm (h2 y (List.mem_cons_self ..))
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      simp at heq
      exact absurd heq.1 (h1 x (List.mem_cons_self ..))
    | cons y ys =>
      simp at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨hl, hr⟩ := ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
                           (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htail
      exact ⟨congrArg (x :: ·) hl, hr⟩

private theorem encState_inj {n : Nat} {s₁ s₂ : State}
    (hd1 : IsPartitionOfDeck n s₁) (hd2 : IsPartitionOfDeck n s₂)
    (heq : encState n s₁ = encState n s₂) : s₁ = s₂ := by
  have hb1 : ∀ x ∈ s₁.pA ++ [0] ++ s₁.pB ++ [0] ++ s₁.pC, x + 1 < n + 2 := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (((ha | rfl) | hb) | rfl) | hc
    · have := (hd1.2.2 x (by simp [ha])).2; omega
    · omega
    · have := (hd1.2.2 x (by simp [hb])).2; omega
    · omega
    · have := (hd1.2.2 x (by simp [hc])).2; omega
  have hb2 : ∀ x ∈ s₂.pA ++ [0] ++ s₂.pB ++ [0] ++ s₂.pC, x + 1 < n + 2 := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (((ha | rfl) | hb) | rfl) | hc
    · have := (hd2.2.2 x (by simp [ha])).2; omega
    · omega
    · have := (hd2.2.2 x (by simp [hb])).2; omega
    · omega
    · have := (hd2.2.2 x (by simp [hc])).2; omega
  have hlist := encList_inj (by omega) hb1 hb2 heq
  simp only [List.append_assoc, List.singleton_append] at hlist
  have hnzA1 : ∀ x ∈ s₁.pA, x ≠ 0 := fun x hx => by have := (hd1.2.2 x (by simp [hx])).1; omega
  have hnzA2 : ∀ x ∈ s₂.pA, x ≠ 0 := fun x hx => by have := (hd2.2.2 x (by simp [hx])).1; omega
  have hnzB1 : ∀ x ∈ s₁.pB, x ≠ 0 := fun x hx => by have := (hd1.2.2 x (by simp [hx])).1; omega
  have hnzB2 : ∀ x ∈ s₂.pB, x ≠ 0 := fun x hx => by have := (hd2.2.2 x (by simp [hx])).1; omega
  obtain ⟨hA, hrest⟩ := split_by_zero hnzA1 hnzA2 hlist
  obtain ⟨hB, hC⟩ := split_by_zero hnzB1 hnzB2 hrest
  cases s₁; cases s₂; simp at hA hB hC; subst hA; subst hB; subst hC; rfl

private theorem activeForever_exists_cycle {n : Nat} {s : State}
    (hdeck : IsPartitionOfDeck n s) (hact : ActiveForever s) :
    ∃ s0 per, 0 < per ∧ IsPartitionOfDeck n s0 ∧
      stepN per s0 = some s0 ∧
      ∀ k, ∃ sk, stepN k s0 = some sk ∧ sk.pA ≠ [] ∧ sk.pB ≠ [] ∧ sk.pC ≠ [] := by
  let st : Nat → State := fun k => (hact k).choose
  have hst : ∀ k, stepN k s = some (st k) := fun k => (hact k).choose_spec.1
  have hst_deck : ∀ k, IsPartitionOfDeck n (st k) := fun k => stepN_preserves_deck hdeck (hst k)
  obtain ⟨a, b, hab, heq⟩ :=
    pigeonhole_nat ((n + 2) ^ (n + 2)) (fun k => encState n (st k)) (fun k => encState_lt (hst_deck k))
  have hst_eq : st a = st b := encState_inj (hst_deck a) (hst_deck b) heq
  refine ⟨st a, b - a, by omega, hst_deck a, ?_, ?_⟩
  · have hba : a + (b - a) = b := by omega
    have h1 := hst b
    rw [← hba, stepN_add, hst a] at h1
    simp only [Option.bind] at h1
    rw [hba, ← hst_eq] at h1
    exact h1
  · intro k
    obtain ⟨sk, hsk, ha, hb, hc⟩ := hact (a + k)
    rw [stepN_add, hst a] at hsk
    simp only [Option.bind] at hsk
    exact ⟨sk, hsk, ha, hb, hc⟩

/-! #### Lemmas 2 & 3 on a cycle: permanent maxima and tail rigidity -/

private inductive Player
  | A | B | C
  deriving DecidableEq

private def pileOf (p : Player) (s : State) : List Nat :=
  match p with
  | .A => s.pA
  | .B => s.pB
  | .C => s.pC

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem le_listMax {x : Nat} {l : List Nat} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listMax]
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem listMax_mem {l : List Nat} (hne : l ≠ []) : listMax l ∈ l := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => simp [listMax]
    | cons z zs =>
      simp only [listMax]
      by_cases h : y ≤ max z (listMax zs)
      · rw [Nat.max_eq_right h]
        exact List.mem_cons_of_mem _ (ih (by simp))
      · rw [Nat.max_eq_left (by omega)]
        exact List.mem_cons_self ..

private def cycleMax (p : Player) (cyc : Nat → State) : Nat → Nat
  | 0 => 0
  | k + 1 => max (listMax (pileOf p (cyc k))) (cycleMax p cyc k)

private theorem le_cycleMax (p : Player) (cyc : Nat → State) (per : Nat) :
    ∀ k < per, ∀ x ∈ pileOf p (cyc k), x ≤ cycleMax p cyc per := by
  induction per with
  | zero => intro k hk; omega
  | succ per ih =>
    intro k hk x hx
    simp only [cycleMax]
    by_cases hkp : k = per
    · subst hkp
      exact Nat.le_trans (le_listMax hx) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih k (by omega) x hx) (Nat.le_max_right _ _)

private theorem cycleMax_mem (p : Player) (cyc : Nat → State) (per : Nat) (hper : 0 < per)
    (hne : ∀ k, pileOf p (cyc k) ≠ []) :
    ∃ k < per, cycleMax p cyc per ∈ pileOf p (cyc k) := by
  induction per with
  | zero => omega
  | succ per ih =>
    cases per with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      simp only [cycleMax, Nat.max_zero]
      exact listMax_mem (hne 0)
    | succ m =>
      change ∃ k < m + 2, max (listMax (pileOf p (cyc (m + 1)))) (cycleMax p cyc (m + 1)) ∈ pileOf p (cyc k)
      by_cases h : listMax (pileOf p (cyc (m + 1))) ≤ cycleMax p cyc (m + 1)
      · obtain ⟨k, hk, hmem⟩ := ih (by omega)
        exact ⟨k, by omega, by rw [Nat.max_eq_right h]; exact hmem⟩
      · exact ⟨m + 1, by omega, by rw [Nat.max_eq_left (Nat.le_of_not_le h)]; exact listMax_mem (hne (m + 1))⟩

private theorem step_gain_card_lt {s s' : State} {p : Player} {x : Nat}
    (hstep : step s = some s') (hnot : x ∉ pileOf p s) (hin : x ∈ pileOf p s') :
    ∃ y ∈ pileOf p s, x < y := by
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
          cases p
          · -- Player.A
            simp only [pileOf] at hnot ⊢
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              simp only [pileOf, List.mem_append, mem_sort3Desc] at hin
              rcases hin with hra | (rfl | rfl | rfl)
              · exact absurd (List.mem_cons_of_mem _ hra) hnot
              · exact absurd (List.mem_cons_self ..) hnot
              · have hne : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
                exact ⟨a, List.mem_cons_self .., by omega⟩
              · have hne : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
                exact ⟨a, List.mem_cons_self .., by omega⟩
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hin; exact absurd (List.mem_cons_of_mem _ hin) hnot
              · simp only [hBwin, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hin; exact absurd (List.mem_cons_of_mem _ hin) hnot
          · -- Player.B
            simp only [pileOf] at hnot ⊢
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp only [pileOf] at hin; exact absurd (List.mem_cons_of_mem _ hin) hnot
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf, List.mem_append, mem_sort3Desc] at hin
                rcases hin with hrb | (rfl | rfl | rfl)
                · exact absurd (List.mem_cons_of_mem _ hrb) hnot
                · have hne : x ≠ b := fun h => hnot (h ▸ List.mem_cons_self ..)
                  exact ⟨b, List.mem_cons_self .., by omega⟩
                · exact absurd (List.mem_cons_self ..) hnot
                · have hne : x ≠ b := fun h => hnot (h ▸ List.mem_cons_self ..)
                  exact ⟨b, List.mem_cons_self .., by omega⟩
              · simp only [hBwin, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hin; exact absurd (List.mem_cons_of_mem _ hin) hnot
          · -- Player.C
            simp only [pileOf] at hnot ⊢
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp only [pileOf] at hin; exact absurd (List.mem_cons_of_mem _ hin) hnot
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hin; exact absurd (List.mem_cons_of_mem _ hin) hnot
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf, List.mem_append, mem_sort3Desc] at hin
                rcases hin with hrc | (rfl | rfl | rfl)
                · exact absurd (List.mem_cons_of_mem _ hrc) hnot
                · exact ⟨c, List.mem_cons_self .., by omega⟩
                · exact ⟨c, List.mem_cons_self .., by omega⟩
                · exact absurd (List.mem_cons_self ..) hnot

private theorem cyc_add_mul {cyc : Nat → State} {per : Nat}
    (hperiodic : ∀ k, cyc (k + per) = cyc k) (k q : Nat) :
    cyc (k + per * q) = cyc k := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hperiodic, ih]

private theorem mem_pile_stays_on_cycle {cyc : Nat → State} {per : Nat} (hper : 0 < per)
    (hstep : ∀ k, step (cyc k) = some (cyc (k + 1)))
    (hperiodic : ∀ k, cyc (k + per) = cyc k)
    (p : Player) (hne : ∀ k, pileOf p (cyc k) ≠ []) :
    let M := cycleMax p cyc per
    ∀ k, M ∈ pileOf p (cyc k) := by
  intro M
  have hle_all : ∀ k, ∀ x ∈ pileOf p (cyc k), x ≤ M := by
    intro k x hx
    have hdm := Nat.div_add_mod k per
    have hdiv : k = k % per + per * (k / per) := by omega
    have hmod : cyc k = cyc (k % per) := by
      conv => lhs; rw [hdiv]
      exact cyc_add_mul hperiodic (k % per) (k / per)
    rw [hmod] at hx
    exact le_cycleMax p cyc per (k % per) (Nat.mod_lt _ hper) x hx
  have hno_gain : ∀ k, M ∉ pileOf p (cyc k) → M ∉ pileOf p (cyc (k + 1)) := by
    intro k hnot hin
    obtain ⟨y, hy, hlt⟩ := step_gain_card_lt (hstep k) hnot hin
    have hle := hle_all k y hy
    omega
  obtain ⟨k0, _, hk0⟩ := cycleMax_mem p cyc per hper hne
  intro k
  refine Classical.byContradiction fun hnot => ?_
  have hall_out : ∀ d, M ∉ pileOf p (cyc (k + d)) := by
    intro d
    induction d with
    | zero => simpa using hnot
    | succ d ih => rw [← Nat.add_assoc]; exact hno_gain (k + d) ih
  have hdm := Nat.div_add_mod k per
  have hmod_lt := Nat.mod_lt k hper
  have hge : k ≤ per * (k / per + 1) + k0 := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  let d := per * (k / per + 1) + k0 - k
  have heq : k + d = k0 + per * (k / per + 1) := by omega
  have hreach : cyc (k + d) = cyc k0 := by
    rw [heq]; exact cyc_add_mul hperiodic k0 (k / per + 1)
  exact hall_out d (hreach ▸ hk0)

private def tailAfter (M : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = M then xs.length else tailAfter M xs

private theorem tailAfter_append_of_mem {M : Nat} {l₁ l₂ : List Nat} (h : M ∈ l₁) :
    tailAfter M (l₁ ++ l₂) = tailAfter M l₁ + l₂.length := by
  induction l₁ with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, tailAfter]
    by_cases hxm : x = M
    · simp [hxm, List.length_append]
    · simp only [hxm, ↓reduceIte]
      have hxs : M ∈ xs := by cases h with | head => contradiction | tail _ h' => exact h'
      exact ih hxs

private theorem tailAfter_lt_len {M : Nat} {l : List Nat} (h : M ∈ l) :
    tailAfter M l < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [tailAfter, List.length_cons]
    by_cases hxm : x = M
    · simp [hxm]
    · simp only [hxm, ↓reduceIte]
      have hxs : M ∈ xs := by cases h with | head => contradiction | tail _ h' => exact h'
      have := ih hxs; omega

private theorem head_eq_of_tailAfter_eq_pred {M : Nat} {x : Nat} {xs : List Nat}
    (hmem : M ∈ x :: xs) (htail : tailAfter M (x :: xs) = xs.length) :
    x = M := by
  refine Classical.byContradiction fun hne => ?_
  simp only [tailAfter, hne, ↓reduceIte] at htail
  have hxs : M ∈ xs := by cases hmem with | head => exact absurd rfl hne | tail _ h => exact h
  have hlt := tailAfter_lt_len hxs
  omega

private def idxOf (M : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = M then 0 else 1 + idxOf M xs

private theorem idxOf_append_of_mem {M : Nat} {l₁ l₂ : List Nat} (h : M ∈ l₁) :
    idxOf M (l₁ ++ l₂) = idxOf M l₁ := by
  induction l₁ with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, idxOf]
    by_cases hxm : x = M
    · simp [hxm]
    · simp only [hxm, ↓reduceIte]
      have hxs : M ∈ xs := by cases h with | head => contradiction | tail _ h' => exact h'
      rw [ih hxs]

private theorem tailAfter_append_head {M y z : Nat} {l : List Nat} (hnot : M ∉ l) :
    tailAfter M (l ++ [M, y, z]) = 2 := by
  induction l with
  | nil => simp [tailAfter]
  | cons u us ih =>
    have hu : u ≠ M := fun h => hnot (h ▸ List.mem_cons_self ..)
    simp only [List.cons_append, tailAfter, hu, ↓reduceIte]
    exact ih (fun h => hnot (List.mem_cons_of_mem _ h))

private theorem tailAfter_step_of_mem {n : Nat} {s s' : State} {p : Player} {M : Nat}
    (hdeck : IsPartitionOfDeck n s) (hstep : step s = some s')
    (hM_s : M ∈ pileOf p s) (hM_s' : M ∈ pileOf p s') :
    (pileOf p s).head? = some M ∧ tailAfter M (pileOf p s') = 2 ∨
    ((pileOf p s).head? ≠ some M ∧
      idxOf M (pileOf p s') + 1 = idxOf M (pileOf p s) ∧
      tailAfter M (pileOf p s') % 3 = tailAfter M (pileOf p s) % 3) := by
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
          have hnd := hdeck.2.1
          simp only at hnd
          rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd
          obtain ⟨hndA, ⟨hndB, hndC, _⟩, _⟩ := hnd
          rw [List.nodup_cons] at hndA hndB hndC
          simp only [step] at hstep
          cases p
          · -- Player.A
            simp only [pileOf] at hM_s ⊢
            by_cases haM : a = M
            · subst haM
              by_cases hAwin : a ≥ b ∧ a ≥ c
              · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                obtain ⟨y, z, htr⟩ := sort3Desc_head_of_max hAwin.1 hAwin.2
                left; refine ⟨rfl, ?_⟩
                simp only [pileOf, htr]
                exact tailAfter_append_head hndA.1
              · simp only [hAwin, ↓reduceIte] at hstep
                by_cases hBwin : b ≥ a ∧ b ≥ c
                · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf] at hM_s'; exact absurd hM_s' hndA.1
                · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf] at hM_s'; exact absurd hM_s' hndA.1
            · have hMra : M ∈ ra := by cases hM_s with | head => exact absurd rfl haM | tail _ h => exact h
              right; refine ⟨by simp [haM], ?_, ?_⟩
              · by_cases hAwin : a ≥ b ∧ a ≥ c
                · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf, idxOf, haM, ↓reduceIte, idxOf_append_of_mem hMra]; omega
                · simp only [hAwin, ↓reduceIte] at hstep
                  by_cases hBwin : b ≥ a ∧ b ≥ c
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, idxOf, haM, ↓reduceIte]; omega
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, idxOf, haM, ↓reduceIte]; omega
              · by_cases hAwin : a ≥ b ∧ a ≥ c
                · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf, tailAfter, haM, ↓reduceIte, tailAfter_append_of_mem hMra, sort3Desc_len]; omega
                · simp only [hAwin, ↓reduceIte] at hstep
                  by_cases hBwin : b ≥ a ∧ b ≥ c
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, tailAfter, haM, ↓reduceIte]
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, tailAfter, haM, ↓reduceIte]
          · -- Player.B
            simp only [pileOf] at hM_s ⊢
            by_cases hbM : b = M
            · subst hbM
              by_cases hAwin : a ≥ b ∧ a ≥ c
              · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hM_s'; exact absurd hM_s' hndB.1
              · simp only [hAwin, ↓reduceIte] at hstep
                by_cases hBwin : b ≥ a ∧ b ≥ c
                · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  have hba : b > a := by omega
                  obtain ⟨y, z, htr⟩ := sort3Desc_head_of_max_b hba hBwin.2
                  left; refine ⟨rfl, ?_⟩
                  simp only [pileOf, htr]
                  exact tailAfter_append_head hndB.1
                · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf] at hM_s'; exact absurd hM_s' hndB.1
            · have hMrb : M ∈ rb := by cases hM_s with | head => exact absurd rfl hbM | tail _ h => exact h
              right; refine ⟨by simp [hbM], ?_, ?_⟩
              · by_cases hAwin : a ≥ b ∧ a ≥ c
                · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf, idxOf, hbM, ↓reduceIte]; omega
                · simp only [hAwin, ↓reduceIte] at hstep
                  by_cases hBwin : b ≥ a ∧ b ≥ c
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, idxOf, hbM, ↓reduceIte, idxOf_append_of_mem hMrb]; omega
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, idxOf, hbM, ↓reduceIte]; omega
              · by_cases hAwin : a ≥ b ∧ a ≥ c
                · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf, tailAfter, hbM, ↓reduceIte]
                · simp only [hAwin, ↓reduceIte] at hstep
                  by_cases hBwin : b ≥ a ∧ b ≥ c
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, tailAfter, hbM, ↓reduceIte, tailAfter_append_of_mem hMrb, sort3Desc_len]; omega
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, tailAfter, hbM, ↓reduceIte]
          · -- Player.C
            simp only [pileOf] at hM_s ⊢
            by_cases hcM : c = M
            · subst hcM
              by_cases hAwin : a ≥ b ∧ a ≥ c
              · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hM_s'; exact absurd hM_s' hndC.1
              · simp only [hAwin, ↓reduceIte] at hstep
                by_cases hBwin : b ≥ a ∧ b ≥ c
                · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf] at hM_s'; exact absurd hM_s' hndC.1
                · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  have hca : c > a := by omega
                  have hcb : c > b := by omega
                  obtain ⟨y, z, htr⟩ := sort3Desc_head_of_max_c hca hcb
                  left; refine ⟨rfl, ?_⟩
                  simp only [pileOf, htr]
                  exact tailAfter_append_head hndC.1
            · have hMrc : M ∈ rc := by cases hM_s with | head => exact absurd rfl hcM | tail _ h => exact h
              right; refine ⟨by simp [hcM], ?_, ?_⟩
              · by_cases hAwin : a ≥ b ∧ a ≥ c
                · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf, idxOf, hcM, ↓reduceIte]; omega
                · simp only [hAwin, ↓reduceIte] at hstep
                  by_cases hBwin : b ≥ a ∧ b ≥ c
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, idxOf, hcM, ↓reduceIte]; omega
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, idxOf, hcM, ↓reduceIte, idxOf_append_of_mem hMrc]; omega
              · by_cases hAwin : a ≥ b ∧ a ≥ c
                · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                  simp only [pileOf, tailAfter, hcM, ↓reduceIte]
                · simp only [hAwin, ↓reduceIte] at hstep
                  by_cases hBwin : b ≥ a ∧ b ≥ c
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, tailAfter, hcM, ↓reduceIte]
                  · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    simp only [pileOf, tailAfter, hcM, ↓reduceIte, tailAfter_append_of_mem hMrc, sort3Desc_len]; omega

private theorem tailAfter_mod3_eq_two {n per : Nat} {cyc : Nat → State} (hper : 0 < per)
    (hdeck : ∀ k, IsPartitionOfDeck n (cyc k))
    (hstep : ∀ k, step (cyc k) = some (cyc (k + 1)))
    (hperiodic : ∀ k, cyc (k + per) = cyc k)
    (p : Player) (M : Nat) (hM : ∀ k, M ∈ pileOf p (cyc k)) :
    ∀ k, tailAfter M (pileOf p (cyc k)) % 3 = 2 := by
  have hexp : ∃ t, (pileOf p (cyc t)).head? = some M := by
    refine Classical.byContradiction fun hno => ?_
    have hdec : ∀ d, idxOf M (pileOf p (cyc d)) + d = idxOf M (pileOf p (cyc 0)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rcases tailAfter_step_of_mem (hdeck d) (hstep d) (hM d) (hM (d + 1)) with ⟨hh, _⟩ | ⟨_, hidx, _⟩
        · exact absurd ⟨d, hh⟩ hno
        · omega
    have := hdec (idxOf M (pileOf p (cyc 0)) + 1)
    omega
  obtain ⟨t0, ht0⟩ := hexp
  have ht1 : tailAfter M (pileOf p (cyc (t0 + 1))) % 3 = 2 := by
    rcases tailAfter_step_of_mem (hdeck t0) (hstep t0) (hM t0) (hM (t0 + 1)) with ⟨_, h2⟩ | ⟨hne, _, _⟩
    · rw [h2]
    · exact absurd ht0 hne
  have hge : ∀ d, tailAfter M (pileOf p (cyc (t0 + 1 + d))) % 3 = 2 := by
    intro d
    induction d with
    | zero => simpa using ht1
    | succ d ih =>
      rw [← Nat.add_assoc]
      rcases tailAfter_step_of_mem (hdeck (t0 + 1 + d)) (hstep (t0 + 1 + d))
          (hM (t0 + 1 + d)) (hM (t0 + 1 + d + 1)) with ⟨_, h2⟩ | ⟨_, _, hmod⟩
      · rw [h2]
      · rw [hmod, ih]
  intro k
  have hdm := Nat.div_add_mod (t0 + 1) per
  have hmod_lt := Nat.mod_lt (t0 + 1) hper
  have hge_k : t0 + 1 ≤ k + per * ((t0 + 1) / per + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [← cyc_add_mul hperiodic k ((t0 + 1) / per + 1)]
  have heq : k + per * ((t0 + 1) / per + 1) = t0 + 1 + (k + per * ((t0 + 1) / per + 1) - (t0 + 1)) := by omega
  rw [heq]
  exact hge _

private theorem no_two_max_on_top {n : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : step s = some s')
    {p q : Player} (hpq : p ≠ q) {Mp Mq : Nat}
    (hMp_head : (pileOf p s).head? = some Mp)
    (hMq_head : (pileOf q s).head? = some Mq)
    (hMp_stay : Mp ∈ pileOf p s') (hMq_stay : Mq ∈ pileOf q s') : False := by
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
          have hnd := hdeck.2.1
          simp only at hnd
          rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd
          obtain ⟨hndA, ⟨hndB, hndC, _⟩, _⟩ := hnd
          rw [List.nodup_cons] at hndA hndB hndC
          simp only [step] at hstep
          cases p <;> cases q <;> try exact absurd rfl hpq
          all_goals
            simp only [pileOf, List.head?_cons, Option.some.injEq] at hMp_head hMq_head
            subst hMp_head; subst hMq_head
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp only [pileOf] at hMp_stay hMq_stay
              first | exact hndB.1 hMp_stay | exact hndB.1 hMq_stay | exact hndC.1 hMp_stay | exact hndC.1 hMq_stay
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hMp_stay hMq_stay
                first | exact hndA.1 hMp_stay | exact hndA.1 hMq_stay | exact hndC.1 hMp_stay | exact hndC.1 hMq_stay
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hMp_stay hMq_stay
                first | exact hndA.1 hMp_stay | exact hndA.1 hMq_stay | exact hndB.1 hMp_stay | exact hndB.1 hMq_stay

private theorem head_eq_M_of_len_three {M : Nat} {l : List Nat}
    (hmem : M ∈ l) (hlen : l.length = 3) (hmod : tailAfter M l % 3 = 2) :
    l.head? = some M := by
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    have hlt := tailAfter_lt_len hmem
    have hxs : xs.length = 2 := by simp at hlen; omega
    have htail : tailAfter M (x :: xs) = 2 := by omega
    have hxM : x = M := head_eq_of_tailAfter_eq_pred hmem (by omega)
    simp [hxM]

private theorem step_sizes_of_head_max {n : Nat} {s s' : State}
    (hdeck : IsPartitionOfDeck n s) (hstep : step s = some s')
    {p : Player} {M : Nat} (hhead : (pileOf p s).head? = some M) (hstay : M ∈ pileOf p s') :
    (pileOf p s').length = (pileOf p s).length + 2 ∧
    ∀ q : Player, q ≠ p → (pileOf q s').length + 1 = (pileOf q s).length := by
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
          have hnd := hdeck.2.1
          simp only at hnd
          rw [List.append_assoc, nodup_append_iff, nodup_append_iff] at hnd
          obtain ⟨hndA, ⟨hndB, hndC, _⟩, _⟩ := hnd
          rw [List.nodup_cons] at hndA hndB hndC
          simp only [step] at hstep
          cases p
          · simp only [pileOf, List.head?_cons, Option.some.injEq] at hhead; subst hhead
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              refine ⟨by simp [pileOf, sort3Desc_len], fun q hq => ?_⟩
              cases q <;> try exact absurd rfl hq
              · simp [pileOf]
              · simp [pileOf]
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hstay; exact absurd hstay hndA.1
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hstay; exact absurd hstay hndA.1
          · simp only [pileOf, List.head?_cons, Option.some.injEq] at hhead; subst hhead
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp only [pileOf] at hstay; exact absurd hstay hndB.1
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                refine ⟨by simp [pileOf, sort3Desc_len], fun q hq => ?_⟩
                cases q <;> try exact absurd rfl hq
                · simp [pileOf]
                · simp [pileOf]
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hstay; exact absurd hstay hndB.1
          · simp only [pileOf, List.head?_cons, Option.some.injEq] at hhead; subst hhead
            by_cases hAwin : a ≥ b ∧ a ≥ c
            · simp only [hAwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              simp only [pileOf] at hstay; exact absurd hstay hndC.1
            · simp only [hAwin, ↓reduceIte] at hstep
              by_cases hBwin : b ≥ a ∧ b ≥ c
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                simp only [pileOf] at hstay; exact absurd hstay hndC.1
              · simp only [hBwin, and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                refine ⟨by simp [pileOf, sort3Desc_len], fun q hq => ?_⟩
                cases q <;> try exact absurd rfl hq
                · simp [pileOf]
                · simp [pileOf]

/-- Without any deal constraint, no initial partition of `n ≤ 11` cards admits
an infinite game in which all three players remain active forever. -/
theorem no_infinite_game_le_11 :
    ∀ n ≤ 11, ∀ s : State, IsPartitionOfDeck n s → ¬ ActiveForever s := by
  intro n hn s hdeck hact
  obtain ⟨s0, per, hper, hs0_deck, hs0_cyc, hs0_act⟩ := activeForever_exists_cycle hdeck hact
  let cyc : Nat → State := fun k => (hs0_act k).choose
  have hcyc_def : ∀ k, stepN k s0 = some (cyc k) := fun k => (hs0_act k).choose_spec.1
  have hcyc_ne : ∀ k (p : Player), pileOf p (cyc k) ≠ [] := by
    intro k p
    have ⟨_, ha, hb, hc⟩ := (hs0_act k).choose_spec
    cases p <;> assumption
  have hcyc_step : ∀ k, step (cyc k) = some (cyc (k + 1)) := by
    intro k
    have h1 := hcyc_def (k + 1)
    rw [stepN_add, hcyc_def k] at h1
    simp only [Option.bind, stepN] at h1
    cases hs : step (cyc k) with
    | none => rw [hs] at h1; contradiction
    | some nxt => rw [hs] at h1; exact congrArg some (Option.some.inj h1)
  have hcyc_per : ∀ k, cyc (k + per) = cyc k := by
    intro k
    have h1 : stepN (per + k) s0 = some (cyc (k + per)) := by
      rw [Nat.add_comm]; exact hcyc_def (k + per)
    rw [stepN_add, hs0_cyc] at h1
    simp only [Option.bind] at h1
    rw [hcyc_def k] at h1
    exact Option.some.inj h1.symm
  have hcyc_deck : ∀ k, IsPartitionOfDeck n (cyc k) :=
    fun k => stepN_preserves_deck hs0_deck (hcyc_def k)
  let M : Player → Nat := fun p => cycleMax p cyc per
  have hM : ∀ p k, M p ∈ pileOf p (cyc k) :=
    fun p => mem_pile_stays_on_cycle hper hcyc_step hcyc_per p (fun k => hcyc_ne k p)
  have htail : ∀ p k, tailAfter (M p) (pileOf p (cyc k)) % 3 = 2 :=
    fun p => tailAfter_mod3_eq_two hper hcyc_deck hcyc_step hcyc_per p (M p) (hM p)
  have hge3 : ∀ p k, 3 ≤ (pileOf p (cyc k)).length := by
    intro p k
    have hlt := tailAfter_lt_len (hM p k)
    have hmod := htail p k
    omega
  have hno_two_3 : ∀ k (p q : Player), p ≠ q →
      (pileOf p (cyc k)).length = 3 → (pileOf q (cyc k)).length = 3 → False := by
    intro k p q hpq hp hq
    exact no_two_max_on_top (hcyc_deck k) (hcyc_step k) hpq
      (head_eq_M_of_len_three (hM p k) hp (htail p k))
      (head_eq_M_of_len_three (hM q k) hq (htail q k))
      (hM p (k + 1)) (hM q (k + 1))
  have hsum : (pileOf .A (cyc 0)).length + (pileOf .B (cyc 0)).length + (pileOf .C (cyc 0)).length = n := by
    have := (hcyc_deck 0).1
    simp only [List.length_append] at this
    exact this
  have h0 := hge3 .A 0
  have h1 := hge3 .B 0
  have h2 := hge3 .C 0
  by_cases ha3 : (pileOf .A (cyc 0)).length = 3
  · by_cases hb3 : (pileOf .B (cyc 0)).length = 3
    · exact hno_two_3 0 .A .B (by decide) ha3 hb3
    · by_cases hc3 : (pileOf .C (cyc 0)).length = 3
      · exact hno_two_3 0 .A .C (by decide) ha3 hc3
      · have hb4 : (pileOf .B (cyc 0)).length = 4 := by omega
        have hc4 : (pileOf .C (cyc 0)).length = 4 := by omega
        have hsz := step_sizes_of_head_max (hcyc_deck 0) (hcyc_step 0)
          (head_eq_M_of_len_three (hM .A 0) ha3 (htail .A 0)) (hM .A 1)
        have hb1 : (pileOf .B (cyc 1)).length = 3 := by
          have h := hsz.2 .B (by decide); simp only [Nat.zero_add] at h; omega
        have hc1 : (pileOf .C (cyc 1)).length = 3 := by
          have h := hsz.2 .C (by decide); simp only [Nat.zero_add] at h; omega
        exact hno_two_3 1 .B .C (by decide) hb1 hc1
  · by_cases hb3 : (pileOf .B (cyc 0)).length = 3
    · by_cases hc3 : (pileOf .C (cyc 0)).length = 3
      · exact hno_two_3 0 .B .C (by decide) hb3 hc3
      · have ha4 : (pileOf .A (cyc 0)).length = 4 := by omega
        have hc4 : (pileOf .C (cyc 0)).length = 4 := by omega
        have hsz := step_sizes_of_head_max (hcyc_deck 0) (hcyc_step 0)
          (head_eq_M_of_len_three (hM .B 0) hb3 (htail .B 0)) (hM .B 1)
        have ha1 : (pileOf .A (cyc 1)).length = 3 := by
          have h := hsz.2 .A (by decide); simp only [Nat.zero_add] at h; omega
        have hc1 : (pileOf .C (cyc 1)).length = 3 := by
          have h := hsz.2 .C (by decide); simp only [Nat.zero_add] at h; omega
        exact hno_two_3 1 .A .C (by decide) ha1 hc1
    · by_cases hc3 : (pileOf .C (cyc 0)).length = 3
      · have ha4 : (pileOf .A (cyc 0)).length = 4 := by omega
        have hb4 : (pileOf .B (cyc 0)).length = 4 := by omega
        have hsz := step_sizes_of_head_max (hcyc_deck 0) (hcyc_step 0)
          (head_eq_M_of_len_three (hM .C 0) hc3 (htail .C 0)) (hM .C 1)
        have ha1 : (pileOf .A (cyc 1)).length = 3 := by
          have h := hsz.2 .A (by decide); simp only [Nat.zero_add] at h; omega
        have hb1 : (pileOf .B (cyc 1)).length = 3 := by
          have h := hsz.2 .B (by decide); simp only [Nat.zero_add] at h; omega
        exact hno_two_3 1 .A .B (by decide) ha1 hb1
      · omega

end ThreePlayerWar
