module

public import BatailleN19Dag.Model
public import BatailleN19Dag.DagCert
public import BatailleN19Dag.CertV2

@[expose] public section

namespace BatailleN19Dag

def phases2 : List Vec6 × List Vec6 × List Vec6 := phasesOf K19_step2

theorem certV2_nodes_ok : checkSlice phases2 certV2Chunks 0 54 = true := by decide
theorem certV2_root_ok : checkRoot certV2Chunks certV2Vertex certV2RootId certV2RootPerm certV2RootPaths = true := by decide

end BatailleN19Dag
