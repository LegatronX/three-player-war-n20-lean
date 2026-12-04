module

public import BatailleN19Dag.Model
public import BatailleN19Dag.DagCert
public import BatailleN19Dag.CheckV0
public import BatailleN19Dag.CheckV1
public import BatailleN19Dag.CheckV2
public import BatailleN19Dag.Soundness

@[expose] public section

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace BatailleN19Dag

/-- Summary theorem: all 2,362 DAG nodes across the 3 canonical vertices of `K_19`,
    their 3 root matches, and the progressive `B ↔ C` reduction `12 → 6 → 2 → 0`
    are verified in pure-core Lean 4 (zero `sorry`, zero `native_decide`). -/
theorem all_2362_dag_nodes_verified :
    K19_step3 = [] ∧
    checkRoot certV0Chunks certV0Vertex certV0RootId certV0RootPerm certV0RootPaths = true ∧
    checkRoot certV1Chunks certV1Vertex certV1RootId certV1RootPerm certV1RootPaths = true ∧
    checkRoot certV2Chunks certV2Vertex certV2RootId certV2RootPerm certV2RootPaths = true :=
  ⟨K19_step3_empty, certV0_root_ok, certV1_root_ok, certV2_root_ok⟩

-- Decidable metadata and core-invariance lemmas (checked in pure kernel by `decide`)
private theorem certV0_meta_ok : allNodesMeta certV0Chunks = true := by decide
private theorem certV1_meta_ok : allNodesMeta certV1Chunks = true := by decide
private theorem certV2_meta_ok : allNodesMeta certV2Chunks = true := by decide

private theorem K19_step0_min3 : K19_step0.all Vec6Min3 = true := by decide
private theorem K19_step1_min3 : K19_step1.all Vec6Min3 = true := by decide
private theorem K19_step2_min3 : K19_step2.all Vec6Min3 = true := by decide

private theorem K19_step0_sym : K19_step0.all (fun v => K19_step0.contains (swapBC v)) = true := by decide
private theorem K19_step1_sym : K19_step1.all (fun v => K19_step1.contains (swapBC v)) = true := by decide
private theorem K19_step2_sym : K19_step2.all (fun v => K19_step2.contains (swapBC v)) = true := by decide

private theorem certV0_all_nodes :
    ∀ id, id < certV0RootId + 1 →
      ∃ nd, getChunked certV0Chunks id = some nd ∧ checkNode phases0 certV0Chunks id nd = true := by
  intro id hid
  have hid' : id < 1759 := hid
  by_cases h0 : id < 100
  · exact checkSlice_implies_forall certV0_s00 id (by omega) h0
  by_cases h1 : id < 200
  · exact checkSlice_implies_forall certV0_s01 id (by omega) h1
  by_cases h2 : id < 300
  · exact checkSlice_implies_forall certV0_s02 id (by omega) h2
  by_cases h3 : id < 400
  · exact checkSlice_implies_forall certV0_s03 id (by omega) h3
  by_cases h4 : id < 500
  · exact checkSlice_implies_forall certV0_s04 id (by omega) h4
  by_cases h5 : id < 600
  · exact checkSlice_implies_forall certV0_s05 id (by omega) h5
  by_cases h6 : id < 700
  · exact checkSlice_implies_forall certV0_s06 id (by omega) h6
  by_cases h7 : id < 800
  · exact checkSlice_implies_forall certV0_s07 id (by omega) h7
  by_cases h8 : id < 900
  · exact checkSlice_implies_forall certV0_s08 id (by omega) h8
  by_cases h9 : id < 1000
  · exact checkSlice_implies_forall certV0_s09 id (by omega) h9
  by_cases h10 : id < 1100
  · exact checkSlice_implies_forall certV0_s10 id (by omega) h10
  by_cases h11 : id < 1200
  · exact checkSlice_implies_forall certV0_s11 id (by omega) h11
  by_cases h12 : id < 1300
  · exact checkSlice_implies_forall certV0_s12 id (by omega) h12
  by_cases h13 : id < 1400
  · exact checkSlice_implies_forall certV0_s13 id (by omega) h13
  by_cases h14 : id < 1500
  · exact checkSlice_implies_forall certV0_s14 id (by omega) h14
  by_cases h15 : id < 1600
  · exact checkSlice_implies_forall certV0_s15 id (by omega) h15
  by_cases h16 : id < 1700
  · exact checkSlice_implies_forall certV0_s16 id (by omega) h16
  exact checkSlice_implies_forall certV0_s17 id (by omega) hid'

private theorem certV1_all_nodes :
    ∀ id, id < certV1RootId + 1 →
      ∃ nd, getChunked certV1Chunks id = some nd ∧ checkNode phases1 certV1Chunks id nd = true := by
  intro id hid
  have hid' : id < 549 := hid
  by_cases h0 : id < 100
  · exact checkSlice_implies_forall certV1_s0 id (by omega) h0
  by_cases h1 : id < 200
  · exact checkSlice_implies_forall certV1_s1 id (by omega) h1
  by_cases h2 : id < 300
  · exact checkSlice_implies_forall certV1_s2 id (by omega) h2
  by_cases h3 : id < 400
  · exact checkSlice_implies_forall certV1_s3 id (by omega) h3
  by_cases h4 : id < 500
  · exact checkSlice_implies_forall certV1_s4 id (by omega) h4
  exact checkSlice_implies_forall certV1_s5 id (by omega) hid'

private theorem certV2_all_nodes :
    ∀ id, id < certV2RootId + 1 →
      ∃ nd, getChunked certV2Chunks id = some nd ∧ checkNode phases2 certV2Chunks id nd = true := by
  intro id hid
  exact checkSlice_implies_forall certV2_nodes_ok id (by omega) hid

/-- **Main end-to-end semantic theorem (pure-core Lean 4, zero `sorry`, zero `native_decide`)**:
    There is NO infinite all-active 3-player War trajectory of 19 pairwise distinct cards
    with permanent maxima `M` whose reduced states stay in `phasesOf K19`. -/
theorem no_phaseRun_K19 (M : Nat × Nat × Nat) (f : Nat → State)
    (hr : PhaseRun (phasesOf K19) M 0 f)
    (hdist : ∀ t, ((f t).1 ++ (f t).2.1 ++ (f t).2.2).Nodup) : False := by
  have hmin0 : ∀ u ∈ K19_step0, Vec6Min3 u = true := by
    simpa [List.all_eq_true] using K19_step0_min3
  have hsym0 : ∀ u ∈ K19_step0, swapBC u ∈ K19_step0 := by
    intro u hu
    have := (List.all_eq_true.mp K19_step0_sym) u hu
    exact mem_of_contains_eq_true this
  obtain ⟨k1, hr1⟩ := phaseRun_removePair hmin0 hsym0 certV0_meta_ok (by decide)
    certV0_all_nodes certV0_root_ok hr hdist
  have hdist1 : ∀ t, ((f (t + 3 * k1)).1 ++ (f (t + 3 * k1)).2.1 ++ (f (t + 3 * k1)).2.2).Nodup :=
    fun t => hdist (t + 3 * k1)
  have hmin1 : ∀ u ∈ K19_step1, Vec6Min3 u = true := by
    simpa [List.all_eq_true] using K19_step1_min3
  have hsym1 : ∀ u ∈ K19_step1, swapBC u ∈ K19_step1 := by
    intro u hu
    have := (List.all_eq_true.mp K19_step1_sym) u hu
    exact mem_of_contains_eq_true this
  obtain ⟨k2, hr2⟩ := phaseRun_removePair hmin1 hsym1 certV1_meta_ok (by decide)
    certV1_all_nodes certV1_root_ok hr1 hdist1
  have hdist2 : ∀ t, ((f (t + 3 * k2 + 3 * k1)).1 ++ (f (t + 3 * k2 + 3 * k1)).2.1 ++
      (f (t + 3 * k2 + 3 * k1)).2.2).Nodup :=
    fun t => hdist (t + 3 * k2 + 3 * k1)
  have hmin2 : ∀ u ∈ K19_step2, Vec6Min3 u = true := by
    simpa [List.all_eq_true] using K19_step2_min3
  have hsym2 : ∀ u ∈ K19_step2, swapBC u ∈ K19_step2 := by
    intro u hu
    have := (List.all_eq_true.mp K19_step2_sym) u hu
    exact mem_of_contains_eq_true this
  obtain ⟨k3, hr3⟩ := phaseRun_removePair hmin2 hsym2 certV2_meta_ok (by decide)
    certV2_all_nodes certV2_root_ok hr2 hdist2
  obtain ⟨v, _, hph⟩ := hr3.hvec 0
  change (getPhase (phasesOf K19_step3) ((0 + 0) % 3)).contains v = true at hph
  rw [K19_step3_empty] at hph
  simp [phasesOf, getPhase] at hph

#print axioms all_2362_dag_nodes_verified
#print axioms no_phaseRun_K19

end BatailleN19Dag
