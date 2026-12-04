module

public import BatailleN19Dag.Model

@[expose] public section

/-!
# Static DAG Certificate Types and Zero-Search Pure-Kernel Checker

Pure-core Lean 4 (no Mathlib, no `sorry`, no `native_decide`).
Verifies every node of a static DAG certificate in a single linear pass
using explicit short transitivity paths (max length 3) instead of Floyd-Warshall.
-/

namespace BatailleN19Dag

/-- A slot in a lazy pile: either a single card label or an unordered pair of losing cards. -/
inductive Slot where
  | s (a : Nat)
  | p (a b : Nat)
  deriving DecidableEq, Repr

/-- A single branch of a `SPLIT_PAIR` rule. -/
structure PairBranch where
  hi : Nat
  lo : Nat
  child : Nat
  perm : List Nat
  paths : List (List Nat)
  deriving DecidableEq, Repr

/-- Outcome for one winner `w ∈ {0, 1, 2}` in a `WINNERS` rule. -/
inductive WinEdge where
  | phaseOut
  | maxLoss (loser : Nat)
  | contra (cx cy : Nat) (path : List Nat)
  | child (cid : Nat) (perm : List Nat) (pairOrder : Nat) (ordPath : List Nat) (paths : List (List Nat))
  deriving DecidableEq, Repr

/-- Refutation rule applied at a DAG node. -/
inductive NodeRule where
  | phaseNode
  | knownPair (sp hi lo : Nat) (ordPath : List Nat) (cid : Nat) (perm : List Nat) (paths : List (List Nat))
  | splitPair (sp : Nat) (b1 b2 : PairBranch)
  | winners (e0 e1 e2 : WinEdge)
  deriving DecidableEq, Repr

/-- A node in the static refutation DAG. -/
structure CertNode where
  id : Nat
  phase : Nat
  lens : Nat × Nat × Nat
  mxPos : Nat × Nat × Nat
  mx : Nat × Nat × Nat
  piles : List Slot × List Slot × List Slot
  coreGt : List (Nat × Nat)
  rule : NodeRule
  deriving DecidableEq, Repr

/-- Check that `path = [x0, x1, ..., xk]` starts at `src`, ends at `dst`, and every adjacent
    pair `(xi, x_{i+1})` belongs to `edges`. -/
def checkPathAux (edges : List (Nat × Nat)) : Nat → List Nat → Nat → Bool
  | cur, [], dst => cur == dst
  | cur, nxt :: rest, dst => edges.contains (cur, nxt) && checkPathAux edges nxt rest dst

def checkPath (edges : List (Nat × Nat)) (src dst : Nat) : List Nat → Bool
  | [] => false
  | x :: rest => x == src && checkPathAux edges x rest dst

/-- Check that `paths` witnesses every `(ca, cb) ∈ childCore` mapped by `perm` in `edges`. -/
def applyPerm (perm : List Nat) (x : Nat) : Nat :=
  perm.getD x 99

def checkCorePaths (edges : List (Nat × Nat)) (perm : List Nat) :
    List (Nat × Nat) → List (List Nat) → Bool
  | [], [] => true
  | (ca, cb) :: cs, p :: ps =>
    checkPath edges (applyPerm perm ca) (applyPerm perm cb) p && checkCorePaths edges perm cs ps
  | _, _ => false

/-- Check that `perm` is a bijection on `{0, ..., 18}`. -/
def checkPerm19 (perm : List Nat) : Bool :=
  perm.length == 19 && (List.range 19).all fun x => perm.contains x

/-- Check that one slot maps to an expected slot under `perm` (unordered for pairs). -/
def checkSlotIso (perm : List Nat) : Slot → Slot → Bool
  | .s c, .s e => applyPerm perm c == e
  | .p c1 c2, .p e1 e2 =>
    let p1 := applyPerm perm c1
    let p2 := applyPerm perm c2
    (p1 == e1 && p2 == e2) || (p1 == e2 && p2 == e1)
  | _, _ => false

def checkPileIso (perm : List Nat) : List Slot → List Slot → Bool
  | [], [] => true
  | s1 :: r1, s2 :: r2 => checkSlotIso perm s1 s2 && checkPileIso perm r1 r2
  | _, _ => false

def checkIso (child : CertNode) (perm : List Nat)
    (expPiles : List Slot × List Slot × List Slot) (expMx : Nat × Nat × Nat)
    (expPhase : Nat) (edges : List (Nat × Nat)) (paths : List (List Nat)) : Bool :=
  checkPerm19 perm &&
  child.phase == expPhase &&
  applyPerm perm child.mx.1 == expMx.1 &&
  applyPerm perm child.mx.2.1 == expMx.2.1 &&
  applyPerm perm child.mx.2.2 == expMx.2.2 &&
  checkPileIso perm child.piles.1 expPiles.1 &&
  checkPileIso perm child.piles.2.1 expPiles.2.1 &&
  checkPileIso perm child.piles.2.2 expPiles.2.2 &&
  checkCorePaths edges perm child.coreGt paths

/-- Check well-formedness of a node's piles (`lens`, `mxPos`, and partition of `0..18`). -/
def pileLogicalLen : List Slot → Nat
  | [] => 0
  | .s _ :: r => 1 + pileLogicalLen r
  | .p _ _ :: r => 2 + pileLogicalLen r

def findMxPosAux (m : Nat) : Nat → List Slot → Option Nat
  | _, [] => none
  | idx, .s a :: r => if a == m then some idx else findMxPosAux m (idx + 1) r
  | idx, .p a b :: r => if a == m || b == m then none else findMxPosAux m (idx + 2) r

def pileLabels : List Slot → List Nat
  | [] => []
  | .s a :: r => a :: pileLabels r
  | .p a b :: r => a :: b :: pileLabels r

def checkWellFormed (nd : CertNode) : Bool :=
  let (p0, p1, p2) := nd.piles
  let labs := pileLabels p0 ++ pileLabels p1 ++ pileLabels p2
  pileLogicalLen p0 == nd.lens.1 &&
  pileLogicalLen p1 == nd.lens.2.1 &&
  pileLogicalLen p2 == nd.lens.2.2 &&
  findMxPosAux nd.mx.1 0 p0 == some nd.mxPos.1 &&
  findMxPosAux nd.mx.2.1 0 p1 == some nd.mxPos.2.1 &&
  findMxPosAux nd.mx.2.2 0 p2 == some nd.mxPos.2.2 &&
  labs.length == 19 &&
  (List.range 19).all fun x => labs.contains x

def getPhase (phases : List Vec6 × List Vec6 × List Vec6) (ph : Nat) : List Vec6 :=
  if ph == 0 then phases.1 else if ph == 1 then phases.2.1 else phases.2.2

def getPile (piles : List Slot × List Slot × List Slot) (p : Nat) : List Slot :=
  if p == 0 then piles.1 else if p == 1 then piles.2.1 else piles.2.2

def setPile (piles : List Slot × List Slot × List Slot) (p : Nat) (pl : List Slot) :
    List Slot × List Slot × List Slot :=
  if p == 0 then (pl, piles.2.1, piles.2.2)
  else if p == 1 then (piles.1, pl, piles.2.2)
  else (piles.1, piles.2.1, pl)

def getMx (mx : Nat × Nat × Nat) (p : Nat) : Nat :=
  if p == 0 then mx.1 else if p == 1 then mx.2.1 else mx.2.2

/-- O(1) lookup in a chunked (100-node) certificate array. -/
def getChunked (chunks : Array (Array CertNode)) (idx : Nat) : Option CertNode :=
  let c := idx / 100
  let r := idx % 100
  if hc : c < chunks.size then
    let arr := chunks[c]
    if hr : r < arr.size then some arr[r] else none
  else none

def checkWinEdge (phases : List Vec6 × List Vec6 × List Vec6) (chunks : Array (Array CertNode))
    (nd : CertNode) (w : Nat) (edge : WinEdge) : Bool :=
  let vv : Vec6 := (nd.lens.1, nd.lens.2.1, nd.lens.2.2, nd.mxPos.1, nd.mxPos.2.1, nd.mxPos.2.2)
  let nextPh := (nd.phase + 1) % 3
  match edge with
  | .phaseOut =>
    match relaxedStep vv w with
    | none => true
    | some nv => !(getPhase phases nextPh).contains nv
  | .maxLoss lp =>
    match nd.piles with
    | (.s e0 :: _, .s e1 :: _, .s e2 :: _) =>
      let el := if lp == 0 then e0 else if lp == 1 then e1 else e2
      lp != w && lp < 3 && el == getMx nd.mx lp
    | _ => false
  | .contra cx cy path =>
    match nd.piles with
    | (.s e0 :: _, .s e1 :: _, .s e2 :: _) =>
      let ew := if w == 0 then e0 else if w == 1 then e1 else e2
      let o0 := if w == 0 then e1 else e0
      let o1 := if w == 2 then e1 else e2
      let mxw := getMx nd.mx w
      let validContra :=
        ((cx == o0 || cx == o1) && cy == ew) ||
        (mxw != ew && (cx == o0 || cx == o1) && cy == mxw)
      validContra && checkPath nd.coreGt cx cy path
    | _ => false
  | .child cid perm pairOrder ordPath paths =>
    match nd.piles with
    | (.s e0 :: r0, .s e1 :: r1, .s e2 :: r2) =>
      if cid < nd.id then
        match getChunked chunks cid, relaxedStep vv w with
        | some ch, some _ =>
          let ew := if w == 0 then e0 else if w == 1 then e1 else e2
          let o0 := if w == 0 then e1 else e0
          let o1 := if w == 2 then e1 else e2
          let mxw := getMx nd.mx w
          let added :=
            if mxw != ew then [(ew, o0), (ew, o1), (mxw, o0), (mxw, o1)]
            else [(ew, o0), (ew, o1)]
          let extEdges := added ++ nd.coreGt
          let tailOk :=
            if pairOrder == 1 then checkPath extEdges o0 o1 ordPath
            else if pairOrder == 2 then checkPath extEdges o1 o0 ordPath
            else pairOrder == 0
          let appended : List Slot :=
            if pairOrder == 1 then [.s ew, .s o0, .s o1]
            else if pairOrder == 2 then [.s ew, .s o1, .s o0]
            else [.s ew, .p o0 o1]
          let expPiles :=
            if w == 0 then (r0 ++ appended, r1, r2)
            else if w == 1 then (r0, r1 ++ appended, r2)
            else (r0, r1, r2 ++ appended)
          tailOk && checkIso ch perm expPiles nd.mx nextPh extEdges paths
        | _, _ => false
      else false
    | _ => false

/-- Check one DAG node `nd` (assuming all nodes with index `< nd.id` are already verified). -/
def checkNode (phases : List Vec6 × List Vec6 × List Vec6) (chunks : Array (Array CertNode))
    (expectedId : Nat) (nd : CertNode) : Bool :=
  nd.id == expectedId &&
  checkWellFormed nd &&
  match nd.rule with
  | .phaseNode =>
    let vv : Vec6 := (nd.lens.1, nd.lens.2.1, nd.lens.2.2, nd.mxPos.1, nd.mxPos.2.1, nd.mxPos.2.2)
    !(getPhase phases nd.phase).contains vv
  | .knownPair sp hi lo ordPath cid perm paths =>
    if cid < expectedId then
      match getChunked chunks cid, getPile nd.piles sp with
      | some ch, .p a b :: rest =>
        ((hi == a && lo == b) || (hi == b && lo == a)) &&
        checkPath nd.coreGt hi lo ordPath &&
        let expPiles := setPile nd.piles sp (.s hi :: .s lo :: rest)
        checkIso ch perm expPiles nd.mx nd.phase nd.coreGt paths
      | _, _ => false
    else false
  | .splitPair sp b1 b2 =>
    if b1.child < expectedId && b2.child < expectedId then
      match getChunked chunks b1.child, getChunked chunks b2.child, getPile nd.piles sp with
      | some ch1, some ch2, .p a b :: rest =>
        ((b1.hi == a && b1.lo == b && b2.hi == b && b2.lo == a) ||
         (b1.hi == b && b1.lo == a && b2.hi == a && b2.lo == b)) &&
        let exp1 := setPile nd.piles sp (.s b1.hi :: .s b1.lo :: rest)
        let exp2 := setPile nd.piles sp (.s b2.hi :: .s b2.lo :: rest)
        checkIso ch1 b1.perm exp1 nd.mx nd.phase ((b1.hi, b1.lo) :: nd.coreGt) b1.paths &&
        checkIso ch2 b2.perm exp2 nd.mx nd.phase ((b2.hi, b2.lo) :: nd.coreGt) b2.paths
      | _, _, _ => false
    else false
  | .winners e0 e1 e2 =>
    checkWinEdge phases chunks nd 0 e0 &&
    checkWinEdge phases chunks nd 1 e1 &&
    checkWinEdge phases chunks nd 2 e2

/-- Check a slice `[lo, hi)` of nodes (supports chunked kernel verification). -/
def checkSlice (phases : List Vec6 × List Vec6 × List Vec6) (chunks : Array (Array CertNode))
    (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let idx := lo + k
    match getChunked chunks idx with
    | some nd => checkNode phases chunks idx nd
    | none => false

/-- Check that the root node matches the initial state of vertex `v` with only
    permanent-maximum inequalities `mx[p] > c`. -/
def checkRoot (chunks : Array (Array CertNode)) (v : Vec6) (rootId : Nat)
    (rootPerm : List Nat) (rootPaths : List (List Nat)) : Bool :=
  match getChunked chunks rootId with
  | some nd =>
    let (s0, s1, s2, i0, i1, i2) := v
    let p0 := (List.range s0).map Slot.s
    let p1 := (List.range s1).map fun k => Slot.s (s0 + k)
    let p2 := (List.range s2).map fun k => Slot.s (s0 + s1 + k)
    let mx0 := i0
    let mx1 := s0 + i1
    let mx2 := s0 + s1 + i2
    let e0 := ((List.range s0).filter (· != i0)).map fun k => (mx0, k)
    let e1 := ((List.range s1).filter (· != i1)).map fun k => (mx1, s0 + k)
    let e2 := ((List.range s2).filter (· != i2)).map fun k => (mx2, s0 + s1 + k)
    checkIso nd rootPerm (p0, p1, p2) (mx0, mx1, mx2) 0 (e0 ++ e1 ++ e2) rootPaths
  | none => false

end BatailleN19Dag
