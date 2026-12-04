module

public import BatailleN19Dag.Model
public import BatailleN19Dag.DagCert
public import BatailleN19Dag.CertV0

@[expose] public section

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace BatailleN19Dag

def phases0 : List Vec6 × List Vec6 × List Vec6 := phasesOf K19_step0

theorem certV0_s00 : checkSlice phases0 certV0Chunks 0 100 = true := by decide
theorem certV0_s01 : checkSlice phases0 certV0Chunks 100 200 = true := by decide
theorem certV0_s02 : checkSlice phases0 certV0Chunks 200 300 = true := by decide
theorem certV0_s03 : checkSlice phases0 certV0Chunks 300 400 = true := by decide
theorem certV0_s04 : checkSlice phases0 certV0Chunks 400 500 = true := by decide
theorem certV0_s05 : checkSlice phases0 certV0Chunks 500 600 = true := by decide
theorem certV0_s06 : checkSlice phases0 certV0Chunks 600 700 = true := by decide
theorem certV0_s07 : checkSlice phases0 certV0Chunks 700 800 = true := by decide
theorem certV0_s08 : checkSlice phases0 certV0Chunks 800 900 = true := by decide
theorem certV0_s09 : checkSlice phases0 certV0Chunks 900 1000 = true := by decide
theorem certV0_s10 : checkSlice phases0 certV0Chunks 1000 1100 = true := by decide
theorem certV0_s11 : checkSlice phases0 certV0Chunks 1100 1200 = true := by decide
theorem certV0_s12 : checkSlice phases0 certV0Chunks 1200 1300 = true := by decide
theorem certV0_s13 : checkSlice phases0 certV0Chunks 1300 1400 = true := by decide
theorem certV0_s14 : checkSlice phases0 certV0Chunks 1400 1500 = true := by decide
theorem certV0_s15 : checkSlice phases0 certV0Chunks 1500 1600 = true := by decide
theorem certV0_s16 : checkSlice phases0 certV0Chunks 1600 1700 = true := by decide
theorem certV0_s17 : checkSlice phases0 certV0Chunks 1700 1759 = true := by decide
theorem certV0_root_ok : checkRoot certV0Chunks certV0Vertex certV0RootId certV0RootPerm certV0RootPaths = true := by decide

end BatailleN19Dag
