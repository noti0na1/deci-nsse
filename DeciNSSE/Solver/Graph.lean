import DeciNSSE.Semantics.Regular

/-! # Reachable graph compaction for typed transition systems

An untrusted breadth-first traversal over any hashable state type `S` discovers
reachable states and edge indices. A linear-time (`O(|states| * n)`) validation
check certifies the tabulated `Vector`-backed `TreeGraph`, whose unfolding matches
the transition system exactly without ever constructing or numbering the full
ambient state space.

## Main declarations

- `Solver.Graph.walkSys`: deterministic walk along a typed transition system.
- `Solver.Graph.ValidSystem`, `Solver.Graph.checkSystem`, `Solver.Graph.checkSystem_iff`:
  tabulated subgraph invariant and its `O(s * n)` check.
- `Solver.Graph.ofValidated`, `Solver.Graph.unfold_ofValidated`: tabulated `TreeGraph`
  with `O(1)` label and child lookup and exact unfolding theorem.
- `Solver.Graph.compactSystem`, `Solver.Graph.unfold_compactSystem`: typed-state
  compaction with a lazy fallback graph.
- `Solver.Graph.compact`, `Solver.Graph.unfold_compact`: reachable compaction of an
  existing `TreeGraph`.
-/

namespace DeciNSSE.Solver.Graph

variable {n : ℕ} {S : Type}

/-- Follow a path along a typed transition system `(label, child)`. -/
def walkSys (label : S → Label) (child : S → Fin n → S) (s : S) : List (Fin n) → Option S
  | [] => some s
  | a :: π => if label s = .f then walkSys label child (child s a) π else none

theorem walkSys_append (label : S → Label) (child : S → Fin n → S) (s : S)
    (π ρ : List (Fin n)) :
    walkSys label child s (π ++ ρ) =
      (walkSys label child s π).bind (fun t => walkSys label child t ρ) := by
  induction π generalizing s with
  | nil => rfl
  | cons a π ih =>
    simp only [List.cons_append, walkSys]
    split <;> simp_all

theorem walkSys_append_singleton (label : S → Label) (child : S → Fin n → S) (s : S)
    (π : List (Fin n)) (a : Fin n) :
    walkSys label child s (π ++ [a]) =
      (walkSys label child s π).bind
        (fun t => if label t = .f then some (child t a) else none) := by
  simp [walkSys_append, walkSys]

/-- A tabulated graph whose root, labels, and constructor edges match `(root, label, child)`. -/
def ValidSystem (root : S) (label : S → Label) (child : S → Fin n → S)
    {sz : ℕ} (rootIdx : Fin sz) (states : Vector S sz)
    (labels : Vector Label sz) (edges : Vector (Vector (Fin sz) n) sz) : Prop :=
  states[rootIdx] = root ∧
  (∀ i : Fin sz, labels[i] = label states[i]) ∧
  (∀ i : Fin sz, labels[i] = .f → ∀ a : Fin n, states[edges[i][a]] = child states[i] a)

/-- Verify root and constructor edge targets in `O(sz * n)` time. -/
def checkSystem [DecidableEq S] (root : S) (child : S → Fin n → S)
    {sz : ℕ} (rootIdx : Fin sz) (states : Vector S sz)
    (labels : Vector Label sz) (edges : Vector (Vector (Fin sz) n) sz) : Bool :=
  decide (states[rootIdx] = root) &&
  (List.finRange sz).all fun i =>
    if labels[i] = .f then
      (List.finRange n).all fun a => decide (states[edges[i][a]] = child states[i] a)
    else true

/-- Given precomputed labels, `checkSystem` accepts exactly the valid systems. -/
theorem checkSystem_iff [DecidableEq S] (root : S) (label : S → Label) (child : S → Fin n → S)
    {sz : ℕ} (rootIdx : Fin sz) (states : Vector S sz)
    (labels : Vector Label sz) (edges : Vector (Vector (Fin sz) n) sz)
    (hl : ∀ i : Fin sz, labels[i] = label states[i]) :
    checkSystem root child rootIdx states labels edges = true ↔
      ValidSystem root label child rootIdx states labels edges := by
  simp only [checkSystem, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, ValidSystem, hl, implies_true, true_and]
  apply and_congr_right
  intro _
  apply forall_congr'; intro i
  by_cases h : label states[i.val] = .f <;> simp [h]

/-- A `TreeGraph` backed by precomputed `Vector`s for `O(1)` label and child lookup. -/
@[implicit_reducible] def ofValidated {sz : ℕ} (rootIdx : Fin sz) (labels : Vector Label sz)
    (edges : Vector (Vector (Fin sz) n) sz) : TreeGraph n where
  size := sz
  root := rootIdx
  label i := labels[i]
  child i a := edges[i][a]

/-- A validated tabulated graph unfolds identically to the underlying transition system. -/
theorem unfold_ofValidated {root : S} {label : S → Label} {child : S → Fin n → S}
    {sz : ℕ} {rootIdx : Fin sz} {states : Vector S sz}
    {labels : Vector Label sz} {edges : Vector (Vector (Fin sz) n) sz}
    (hv : ValidSystem root label child rootIdx states labels edges) (π : List (Fin n)) :
    (ofValidated rootIdx labels edges).unfold.fn π = (walkSys label child root π).map label := by
  obtain ⟨hroot, hlab, hedge⟩ := hv
  have hwalk (i : Fin sz) (w : List (Fin n)) :
      ((ofValidated rootIdx labels edges).walkFrom i w).map (fun j => states[j]) =
        walkSys label child states[i] w := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      rw [TreeGraph.walkFrom, walkSys]
      change (if labels[i] = .f then (ofValidated rootIdx labels edges).walkFrom edges[i][a] w
        else none).map (fun j => states[j]) = _
      rw [hlab i]
      split <;> rename_i hf
      · rw [ih, hedge i (by rw [hlab i]; exact hf) a]
      · rfl
  have h0 := hwalk rootIdx π
  rw [hroot] at h0
  rw [TreeGraph.unfold_fn, TreeGraph.walk]
  calc ((ofValidated rootIdx labels edges).walkFrom rootIdx π).map (fun j => labels[j])
      = ((ofValidated rootIdx labels edges).walkFrom rootIdx π).map
          (label ∘ fun j => states[j]) := by
        congr 1; funext j; exact hlab j
    _ = (((ofValidated rootIdx labels edges).walkFrom rootIdx π).map
          (fun j => states[j])).map label := by
        rw [Option.map_map]
    _ = (walkSys label child root π).map label := congrArg (Option.map label) h0

/-- Untrusted breadth-first discovery of reachable states and child indices. -/
private def bfsStep [BEq S] [Hashable S] (label : S → Label) (child : S → Fin n → S) :
    ℕ → Array S → Std.HashMap S ℕ → Array (Array ℕ) → ℕ → Array S × Array (Array ℕ)
  | 0, states, _, edges, _ => (states, edges)
  | fuel + 1, states, index, edges, cursor =>
    if h : cursor < states.size then
      let s := states[cursor]
      if label s = .f then
        let (states, index, row) := (List.finRange n).foldl
          (fun (st, idx, row) a =>
            let t := child s a
            match idx[t]? with
            | some j => (st, idx, row.push j)
            | none =>
              let j := st.size
              (st.push t, idx.insert t j, row.push j))
          (states, index, Array.emptyWithCapacity n)
        bfsStep label child fuel states index (edges.push row) (cursor + 1)
      else
        bfsStep label child fuel states index (edges.push #[]) (cursor + 1)
    else (states, edges)

/-- Compact a typed transition system to its reachable subgraph, falling back lazily to
`fallback ()` only if discovery exceeds `fuel` or fails validation. -/
def compactSystem [DecidableEq S] [Hashable S]
    (root : S) (label : S → Label) (child : S → Fin n → S)
    (fallback : Unit → TreeGraph n) (fuel : ℕ := 100000) : TreeGraph n :=
  let (states, rawEdges) := bfsStep label child fuel #[root]
    ((.emptyWithCapacity : Std.HashMap S ℕ).insert root 0) #[] 0
  if h0 : 0 < states.size then
    let sz := states.size
    let rootIdx : Fin sz := ⟨0, h0⟩
    let stVec : Vector S sz := ⟨states, rfl⟩
    let lblVec : Vector Label sz := Vector.ofFn fun i => label stVec[i]
    let edgeVec : Vector (Vector (Fin sz) n) sz := Vector.ofFn fun i => Vector.ofFn fun a =>
      match rawEdges[i.val]?.bind fun r => r[a.val]? with
      | some j => if hj : j < sz then ⟨j, hj⟩ else rootIdx
      | none => rootIdx
    if checkSystem root child rootIdx stVec lblVec edgeVec then
      ofValidated rootIdx lblVec edgeVec
    else fallback ()
  else fallback ()

/-- Compaction preserves the unfolding whenever `fallback ()` unfolds identically to
`(root, label, child)`. -/
theorem unfold_compactSystem [DecidableEq S] [Hashable S]
    (root : S) (label : S → Label) (child : S → Fin n → S)
    (fallback : Unit → TreeGraph n) (fuel : ℕ)
    (hfb : ∀ π, (fallback ()).unfold.fn π = (walkSys label child root π).map label) :
    (compactSystem root label child fallback fuel).unfold = (fallback ()).unfold := by
  unfold compactSystem
  dsimp only
  split_ifs with h0 hc
  · apply Tree.ext
    funext π
    rw [unfold_ofValidated ((checkSystem_iff root label child _ _ _ _ (by intro i; simp)).mp hc) π,
      hfb π]
  · rfl
  · rfl

/-- Compact an existing `TreeGraph` to its reachable tabulated subgraph. -/
def compact (g : TreeGraph n) (fuel : ℕ := 100000) : TreeGraph n :=
  compactSystem g.root g.label g.child (fun () => g) fuel

/-- Compaction of a `TreeGraph` preserves its unfolding. -/
theorem unfold_compact (g : TreeGraph n) (fuel : ℕ) :
    (compact g fuel).unfold = g.unfold := by
  refine unfold_compactSystem g.root g.label g.child (fun () => g) fuel fun π => ?_
  have hwalk (q : Fin g.size) (w : List (Fin n)) :
      g.walkFrom q w = walkSys g.label g.child q w := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [TreeGraph.walkFrom, walkSys]
      split
      · exact ih _
      · rfl
  simp [TreeGraph.unfold_fn, TreeGraph.walk, hwalk]

end DeciNSSE.Solver.Graph
