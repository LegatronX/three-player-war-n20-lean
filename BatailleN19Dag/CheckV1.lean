module

public import BatailleN19Dag.Model
public import BatailleN19Dag.DagCert
public import BatailleN19Dag.CertV1

@[expose] public section

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace BatailleN19Dag

def phases1 : List Vec6 × List Vec6 × List Vec6 := phasesOf K19_step1

theorem certV1_s0 : checkSlice phases1 certV1Chunks 0 100 = true := by decide
theorem certV1_s1 : checkSlice phases1 certV1Chunks 100 200 = true := by decide
theorem certV1_s2 : checkSlice phases1 certV1Chunks 200 300 = true := by decide
theorem certV1_s3 : checkSlice phases1 certV1Chunks 300 400 = true := by decide
theorem certV1_s4 : checkSlice phases1 certV1Chunks 400 500 = true := by decide
theorem certV1_s5 : checkSlice phases1 certV1Chunks 500 549 = true := by decide
theorem certV1_root_ok : checkRoot certV1Chunks certV1Vertex certV1RootId certV1RootPerm certV1RootPaths = true := by decide

end BatailleN19Dag
