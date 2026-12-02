import DeciNSSE.LowerBound.Stopping.Table
import DeciNSSE.LowerBound.Emitter.Tracks
import DeciNSSE.Data.Words
import Mathlib.Tactic.Ring

/-! # Emitted backbone constraint systems from stopping tables

Given a stopping table `M` over `Fin n`, `emit M` constructs a covariant
constraint system with `3 * M.size + 1` variables (upper backbone, lower
backbone, admission tags / top leaf, and a dummy fallback variable) whose
syntactic traces track `M`'s transitions and admissions.

## Main declarations

- `Query`: packages a constraint system together with its query variables.
- `emit`, `emit_size`: the emitted system and its variable/literal bounds.
- `Emitter.upper_step`, `Emitter.lower_step`, `Emitter.masks`: characterization
  of syntactic traces along the emitted backbones.
-/

namespace DeciNSSE.LowerBound

open scoped List

variable {n : ℕ}

/-- A query packages a constraint list and its variable count together with the two variables to
compare. -/
structure Query (n : ℕ) where
  /-- The number of variables allocated to the system. -/
  vars : ℕ
  /-- The emitted list of flat constraints. -/
  system : ConstraintSystem n vars
  /-- The variable on the left of the query. -/
  x : Var vars
  /-- The variable on the right of the query. -/
  y : Var vars

namespace Emitter

variable (M : StoppingTable (Fin n))

/-- The emitter allocates `3 * M.size + 1` variables. -/
abbrev K := 3 * M.size + 1

/-- Named variable slots of the emitter, mapped bijectively onto `Var (3 * s + 1)`. -/
inductive Slot (s : ℕ) where
  | upper (q : Fin s)
  | lower (q : Fin s)
  | extra (q : Fin s)
  | dummy
  deriving DecidableEq

/-- Pack the emitter slots into `Var (3 * s + 1)`. -/
def Slot.toVar {s : ℕ} : Slot s → Var (3 * s + 1)
  | .upper q => ⟨q.val, by omega⟩
  | .lower q => ⟨s + q.val, by omega⟩
  | .extra q => ⟨2 * s + q.val, by omega⟩
  | .dummy => ⟨3 * s, by omega⟩

theorem Slot.toVar_injective {s : ℕ} : Function.Injective (Slot.toVar (s := s)) := by
  intro a b h
  cases a <;> cases b <;> simp only [toVar, Fin.mk.injEq] at h <;>
    first | rfl | (exfalso; omega) | (congr 1; exact Fin.ext (by omega))

/-- The upper backbone variable represents state `q` on an upper trace. -/
def u (q : Fin M.size) : Var (K M) := Slot.toVar (.upper q)

/-- The lower backbone variable represents state `q` on a lower trace. -/
def l (q : Fin M.size) : Var (K M) := Slot.toVar (.lower q)

/-- The variable equated to top occupies the start state's spare extra slot. -/
def top : Var (K M) := Slot.toVar (.extra M.start)

/-- The dummy variable supplies a child when a state has no upper backbone or incoming admission
tag to offer. -/
def dummy : Var (K M) := Slot.toVar .dummy

/-- The admission tag for `q` records admissions from that state. At the start it is the lower
backbone itself. -/
def tag (q : Fin M.size) : Var (K M) :=
  if q = M.start then l M q else Slot.toVar (.extra q)

/-- List the upper child choices for a successor, including its incoming admission tags and a
dummy if needed. -/
def upper (r : Fin M.size) : List (Var (K M)) :=
  let xs := (if r ∈ M.target then [] else [u M r]) ++
    ((List.finRange M.size).filter fun a => (a, r) ∈ M.pairs).map (tag M)
  if xs.isEmpty then [dummy M] else xs

/-- The lower child choices of a successor are its lower backbone and its tag. -/
def lower (r : Fin M.size) : List (Var (K M)) := [l M r, tag M r]

/-- Form child vectors by varying one direction through its choices and taking the first choice
in each other direction. -/
def vectors {k : ℕ} (choices : Fin n → List (Var k)) (fallback : Var k) :
    List (Fin n → Var k) :=
  (List.finRange n).flatMap fun i =>
    (choices i).map fun v => Function.update (fun j => (choices j).headD fallback) i v

/-- Emit the constructor literals for one state, using the top variable for all lower children
at a target. -/
def row (q : Fin M.size) : ConstraintSystem n (K M) :=
  if q ∈ M.target then [Lit.fLe (fun _ => top M) (l M q)]
  else (vectors (fun i => upper M (M.step q i)) (dummy M)).map (Lit.leF (u M q)) ++
    (vectors (fun i => lower M (M.step q i)) (dummy M)).map (fun a => Lit.fLe a (l M q))

/-- Collect the constructor literals for all states and equate the designated top variable to
top. -/
def system : ConstraintSystem n (K M) := .eqTop (top M) :: (List.finRange M.size).flatMap (row M)

/-! ### Disjointness and injectivity of emitter variables -/

@[simp] theorem u_inj (p q) : u M p = u M q ↔ p = q := by
  simp [u, Slot.toVar_injective.eq_iff]

@[simp] theorem l_inj (p q) : l M p = l M q ↔ p = q := by
  simp [l, Slot.toVar_injective.eq_iff]

@[simp] theorem l_ne_u (p q) : l M p ≠ u M q := by
  simp [l, u, Slot.toVar_injective.ne_iff]

@[simp] theorem u_ne_tag (p q) : u M p ≠ tag M q := by
  unfold tag; split <;> simp [u, l, Slot.toVar_injective.ne_iff]

@[simp] theorem u_ne_dummy (p) : u M p ≠ dummy M := by
  simp [u, dummy, Slot.toVar_injective.ne_iff]

@[simp] theorem l_ne_dummy (p) : l M p ≠ dummy M := by
  simp [l, dummy, Slot.toVar_injective.ne_iff]

@[simp] theorem tag_ne_dummy (p) : tag M p ≠ dummy M := by
  unfold tag; split <;> simp [l, dummy, Slot.toVar_injective.ne_iff]

@[simp] theorem top_ne_l (p) : top M ≠ l M p := by
  simp [top, l, Slot.toVar_injective.ne_iff]

@[simp] theorem top_ne_u (p) : top M ≠ u M p := by
  simp [top, u, Slot.toVar_injective.ne_iff]

@[simp] theorem top_ne_tag (p) : top M ≠ tag M p := by
  unfold tag; split <;> simp_all [top, l, Slot.toVar_injective.ne_iff, Ne.symm]

@[simp] theorem tag_inj (p q) : tag M p = tag M q ↔ p = q := by
  unfold tag; split_ifs <;> simp_all [l, Slot.toVar_injective.eq_iff, Ne.symm]

@[simp] theorem l_eq_tag (p q) : l M p = tag M q ↔ p = M.start ∧ q = M.start := by
  unfold tag; split <;> simp_all [l, Slot.toVar_injective.eq_iff, eq_comm]

/-! ### Child choices and one-step traces -/

private theorem vectors_at {k : ℕ} (f : Fin n → List (Var k)) (d : Var k)
    (hn : ∀ i, f i ≠ []) (i : Fin n) (z : Var k) :
    (∃ a ∈ vectors f d, a i = z) ↔ z ∈ f i := by
  simp only [vectors, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨a, ⟨j, t, ht, rfl⟩, rfl⟩
    by_cases h : i = j
    · subst h; simpa using ht
    · rw [Function.update_of_ne h]
      cases he : f i with
      | nil => exact (hn i he).elim
      | cons x xs => simp
  · intro h
    exact ⟨_, ⟨i, z, h, rfl⟩, by simp⟩

/-- Every state has at least one upper child choice, falling back to the dummy variable if
needed. -/
theorem upper_nonempty (r) : upper M r ≠ [] := by
  have general (xs : List (Var (K M))) : (if xs.isEmpty then [dummy M] else xs) ≠ [] := by
    cases xs <;> simp
  exact general _

/-- Apart from the dummy, the upper children at a state are its own nontarget backbone and the
tags admitted into that state. -/
theorem mem_upper {x} (hd : x ≠ dummy M) (r) :
    x ∈ upper M r ↔ (r ∉ M.target ∧ x = u M r) ∨
      ∃ q, (q, r) ∈ M.pairs ∧ x = tag M q := by
  let xs := (if r ∈ M.target then [] else [u M r]) ++
    ((List.finRange M.size).filter fun a => (a, r) ∈ M.pairs).map (tag M)
  have mem : x ∈ upper M r ↔ x ∈ xs := by
    change x ∈ (if xs.isEmpty then _ else xs) ↔ _
    cases xs <;> simp [hd]
  rw [mem]
  dsimp [xs]; split <;> simp_all [eq_comm]

/-- An upper backbone belongs to the upper child choices exactly at its own nontarget state. -/
theorem u_mem_upper (q r) : u M q ∈ upper M r ↔ q = r ∧ r ∉ M.target := by
  rw [mem_upper M (u_ne_dummy M _)]; simp [and_comm]

/-- A lower backbone belongs to the lower child choices exactly at its own state. -/
theorem l_mem_lower (q r) : l M q ∈ lower M r ↔ q = r := by
  simp [lower]; grind

/-- The lower child choices for an ordinary transition exclude the variable equated to top. -/
theorem top_not_lower (q) : top M ∉ lower M q := by simp [lower]

/-- The lower choices at `q` meet the upper choices at `r` exactly when the table admits the
pair `(q, r)`. -/
theorem meet_iff (q r) :
    (∃ z ∈ lower M q, z ∈ upper M r) ↔ (q, r) ∈ M.pairs := by
  have hm : tag M q ∈ upper M r ↔ (q, r) ∈ M.pairs := by
    rw [mem_upper M (tag_ne_dummy M _)]
    simp [Ne.symm (u_ne_tag M r q)]
  constructor
  · rintro ⟨z, hz, hu⟩
    rcases (show z = l M q ∨ z = tag M q by simpa [lower] using hz) with rfl | rfl
    · rw [mem_upper M (l_ne_dummy M _)] at hu
      rcases hu with ⟨_, he⟩ | ⟨a, ha, he⟩
      · exact (l_ne_u M _ _ he).elim
      · obtain ⟨eq, eq'⟩ := (l_eq_tag M _ _).mp he
        rwa [show q = a from eq.trans eq'.symm]
    · exact hm.mp hu
  · exact fun h => ⟨_, by simp [lower], hm.mpr h⟩

/-- An emitted upper constructor literal is rooted at a nontarget upper backbone and uses one of
its successor child vectors. -/
theorem mem_leF (x a) : Lit.leF x a ∈ system M ↔ ∃ q, x = u M q ∧ q ∉ M.target ∧
    a ∈ vectors (fun i => upper M (M.step q i)) (dummy M) := by
  simp only [system, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro (h | ⟨q, h⟩)
    · cases h
    · unfold row at h; split at h <;> simp_all [eq_comm]
  · rintro ⟨q, rfl, hq, ha⟩
    exact Or.inr ⟨q, by simp [row, hq, ha]⟩

private theorem mem_fLe (x a) : Lit.fLe a x ∈ system M ↔ ∃ q, x = l M q ∧
    (if q ∈ M.target then a = (fun _ => top M)
      else a ∈ vectors (fun i => lower M (M.step q i)) (dummy M)) := by
  simp only [system, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro (h | ⟨q, h⟩)
    · cases h
    · refine ⟨q, ?_⟩
      unfold row at h
      split at h <;> simp_all [eq_comm]
  · rintro ⟨q, rfl, h⟩
    exact Or.inr ⟨q, by unfold row; split <;> simp_all⟩

/-- In the emitted system, the roots of upper and lower constructor literals are disjoint. -/
theorem separated : Separated (system M) := by
  intro x a b hl hu
  obtain ⟨p, rfl, _⟩ := (mem_fLe M _ _).mp hl
  obtain ⟨q, he, _⟩ := (mem_leF M _ _).mp hu
  exact l_ne_u M _ _ he

/-- The only emitted equation to a leaf equates the designated top variable to top. -/
theorem leaf_iff (b : Bool) (x) : leafLit b x ∈ system M ↔ b = true ∧ x = top M := by
  have noLeaf (q) : leafLit b x ∉ row M q := by
    cases b <;> unfold row <;> split <;> simp [leafLit]
  cases b <;> simp [system, leafLit] at noLeaf ⊢ <;> grind

/-- A one-letter upper trace starts at a nontarget upper backbone and reaches an upper child
choice of the successor state. -/
theorem upper_step (i : Fin n) (x z) : Trace (system M) false [i] x z ↔
    ∃ q, x = u M q ∧ q ∉ M.target ∧ z ∈ upper M (M.step q i) := by
  change (∃ a, Lit.leF x a ∈ system M ∧ a i = z) ↔ _
  simp only [mem_leF]
  constructor
  · rintro ⟨a, ⟨q, rfl, hq, ha⟩, rfl⟩
    exact ⟨q, rfl, hq, (vectors_at _ _ (fun _ => upper_nonempty M _) ..).mp ⟨a, ha, rfl⟩⟩
  · rintro ⟨q, rfl, hq, hz⟩
    obtain ⟨a, ha, he⟩ := (vectors_at _ _ (fun _ => upper_nonempty M _) ..).mpr hz
    exact ⟨a, ⟨q, rfl, hq, ha⟩, he⟩

/-- A one-letter lower trace follows the lower backbone to a successor choice, or reaches the
top variable immediately after a target. -/
theorem lower_step (i : Fin n) (x z) : Trace (system M) true [i] x z ↔
    ∃ q, x = l M q ∧ (if q ∈ M.target then z = top M else z ∈ lower M (M.step q i)) := by
  change (∃ a, Lit.fLe a x ∈ system M ∧ a i = z) ↔ _
  simp only [mem_fLe]
  constructor
  · rintro ⟨a, ⟨q, rfl, ha⟩, rfl⟩
    refine ⟨q, rfl, ?_⟩
    by_cases h : q ∈ M.target
    · rw [ite_eq_left h] at ha ⊢; rw [ha]
    · rw [ite_eq_right h] at ha ⊢
      exact (vectors_at (fun j => lower M (M.step q j)) _ (fun _ => by simp [lower]) ..).mp
        ⟨a, ha, rfl⟩
  · rintro ⟨q, rfl, hz⟩
    split at hz <;> rename_i h
    · exact ⟨fun _ => top M, ⟨q, rfl, by simp [h]⟩, hz.symm⟩
    · obtain ⟨a, ha, he⟩ :=
        (vectors_at (fun j => lower M (M.step q j)) (dummy M) (fun _ => by simp [lower]) i z).mpr hz
      exact ⟨a, ⟨q, rfl, by simp [h, ha]⟩, he⟩

/-! ### Multi-step backbone traces up to the first target -/

/-- All proper prefixes of the word end outside the target. -/
def ProperFree (w : List (Fin n)) : Prop := ∀ j < w.length, M.dfa.eval (w.take j) ∉ M.target

instance instDecidableProperFree (w : List (Fin n)) : Decidable (ProperFree M w) :=
  inferInstanceAs (Decidable (∀ j < w.length, M.dfa.eval (w.take j) ∉ M.target))

/-- If every proper prefix of a word avoids targets, the same holds for each prefix of the word. -/
theorem free_take {w} (h : ProperFree M w) (i : ℕ) : ProperFree M (w.take i) := by
  intro j hj
  rw [List.length_take] at hj
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact h j (by omega)

/-- Every proper prefix of a word reaching a target in a stopping table avoids the target set. -/
theorem free_of_target {w} (ht : M.dfa.eval w ∈ M.target) : ProperFree M w := by
  intro j hj bad
  have hne : w.drop j ≠ [] := by rw [ne_eq, List.drop_eq_nil_iff]; omega
  rw [← List.take_append_drop j w, DFA.eval, DFA.evalFrom_of_append] at ht
  exact M.not_target_after_target bad hne ht

/-- If a proper prefix reaches a target, the word has a first such prefix and a letter
immediately after it. -/
theorem first_target {w} (h : ¬ ProperFree M w) :
    ∃ p a, ProperFree M p ∧ M.dfa.eval p ∈ M.target ∧ p ++ [a] <+: w := by
  have hit : ∃ j, j < w.length ∧ M.dfa.eval (w.take j) ∈ M.target := by
    simpa [ProperFree] using h
  let j := Nat.find hit
  have hj := Nat.find_spec hit
  refine ⟨w.take j, w[j]'hj.1, ?_, hj.2, ?_⟩
  · intro i hi
    rw [List.length_take] at hi
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact fun bad => Nat.find_min hit (by omega : i < j) ⟨by omega, bad⟩
  · rw [← List.take_succ_eq_append_getElem hj.1]; exact List.take_prefix ..

/-- The initial upper mask contains only the start upper backbone; any nonempty word uses the
upper child choices of its endpoint. -/
def upperMask (w : List (Fin n)) : List (Var (K M)) :=
  if w = [] then [u M M.start] else upper M (M.dfa.eval w)

/-- The upper mask contains the backbone at `q` exactly when the word ends at `q` and `q` is
outside the target. -/
theorem active_upper (w : List (Fin n)) (q) :
    u M q ∈ upperMask M w ↔ q = M.dfa.eval w ∧ M.dfa.eval w ∉ M.target := by
  cases w with
  | nil => simp [upperMask, StoppingTable.dfa, M.start_clear]
  | cons a w => simp [upperMask, u_mem_upper]

/-- Until a word passes its first target, the upper traces give its upper mask and the lower
traces give the lower choices of its endpoint. -/
theorem masks (w : List (Fin n)) (h : ProperFree M w) :
    (∀ z, Trace (system M) false w (u M M.start) z ↔ z ∈ upperMask M w) ∧
    (∀ z, Trace (system M) true w (l M M.start) z ↔ z ∈ lower M (M.dfa.eval w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [Trace, upperMask, lower, tag, StoppingTable.dfa, eq_comm]
  | append_singleton w a ih =>
    have hw : ProperFree M w := by simpa using free_take M h w.length
    have nt : M.dfa.eval w ∉ M.target := by simpa using h w.length (by simp)
    obtain ⟨hu, hl⟩ := ih hw
    constructor
    · intro z
      rw [trace_append, upperMask, ite_eq_right (by simp), DFA.eval_append_singleton]
      simp only [hu, upper_step]
      constructor
      · rintro ⟨_, hu, q, rfl, hq, hz⟩
        rw [((active_upper M w q).mp hu).1] at hz
        exact hz
      · intro hz
        exact ⟨_, (active_upper M w _).mpr ⟨rfl, nt⟩, _, rfl, nt, hz⟩
    · intro z
      rw [trace_append, DFA.eval_append_singleton]
      simp only [hl, lower_step]
      constructor
      · rintro ⟨_, hl, q, rfl, hz⟩
        rw [(l_mem_lower M ..).mp hl, ite_eq_right nt] at hz
        exact hz
      · intro hz
        exact ⟨_, (l_mem_lower M ..).mpr rfl, _, rfl, by rw [ite_eq_right nt]; exact hz⟩

/-- The first letter after a target extends a lower trace from the initial lower backbone to the
top variable. -/
theorem reaches_top {w} (h : ProperFree M w) (ht : M.dfa.eval w ∈ M.target) (a : Fin n) :
    Trace (system M) true (w ++ [a]) (l M M.start) (top M) := by
  apply (trace_append ..).mpr
  refine ⟨l M (M.dfa.eval w), ((masks M w h).2 _).mpr ((l_mem_lower M ..).mpr rfl), ?_⟩
  exact (lower_step M ..).mpr ⟨_, rfl, by simp [ht]⟩

/-- At positive arity the variables with an upper constructor literal are exactly the nontarget
upper backbones. -/
theorem upper_node (hn : 0 < n) (x) : (∃ a, nodeLit false x a ∈ system M) ↔
    ∃ q, x = u M q ∧ q ∉ M.target := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨q, hq, ht, _⟩ := (mem_leF M x a).mp h
    exact ⟨q, hq, ht⟩
  · rintro ⟨q, rfl, ht⟩
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (upper_nonempty M (M.step q i))
    obtain ⟨a, ha, _⟩ := (upper_step M i _ z).mpr ⟨q, rfl, ht, hz⟩
    exact ⟨a, ha⟩

/-- At positive arity every lower backbone has a lower constructor literal, including at a
target. -/
theorem lower_node (hn : 0 < n) (q) : ∃ a, nodeLit true (l M q) a ∈ system M := by
  let i : Fin n := ⟨0, hn⟩
  by_cases ht : q ∈ M.target
  · exact ⟨_, (mem_fLe M _ _).mpr ⟨q, rfl, by rw [ite_eq_left ht]⟩⟩
  · have ht' := (lower_step M i (l M q) (l M (M.step q i))).mpr ⟨q, rfl, by simp [ht, lower]⟩
    obtain ⟨a, ha, _⟩ := ht'; exact ⟨a, ha⟩

end Emitter

open Emitter

/-- Build a covariant system with upper and lower backbones and a tag for each state. The
start tag is its lower backbone. -/
def emit (M : StoppingTable (Fin n)) : Query n :=
  ⟨K M, system M, u M M.start, l M M.start⟩

private theorem vectors_length {k : ℕ} (choices : Fin n → List (Var k)) (d : Var k)
    {b : ℕ} (h : ∀ i, (choices i).length ≤ b) : (vectors choices d).length ≤ n * b := by
  unfold vectors
  simpa using Words.length_flatMap_le (List.finRange n) _ (c := b) (fun i _ => by simpa using h i)

/-- The emitter uses `3 * M.size + 1` variables, and its literal count is at most quadratic in the
state count and linear in arity. -/
theorem emit_size (M : StoppingTable (Fin n)) : (emit M).vars = 3 * M.size + 1 ∧
    (emit M).system.length ≤ M.size * (1 + n * (M.size + 3)) + 1 := by
  refine ⟨rfl, ?_⟩
  change @List.length (Lit n (3 * M.size + 1)) (_ :: (List.finRange M.size).flatMap _) ≤ _
  rw [List.length_cons]
  apply Nat.add_le_add_right
  apply (Words.length_flatMap_le _ _ (c := 1 + n * (M.size + 3)) ?_).trans
    (by rw [List.length_finRange])
  intro q _
  unfold row
  split
  · simp
  · rw [List.length_append, List.length_map, List.length_map]
    have incoming : ∀ r : Fin M.size, _ := fun r => by
      have h := List.length_filter_le (fun a => decide ((a, r) ∈ M.pairs)) (List.finRange M.size)
      rw [List.length_finRange] at h
      exact h
    apply (Nat.add_le_add (vectors_length _ _ (b := M.size + 1) ?_)
      (vectors_length _ _ (b := 2) (by simp [lower]))).trans (by ring_nf; omega)
    intro i
    dsimp only [upper]
    have h := incoming (M.step q i)
    split_ifs <;> simp only [List.length_singleton, List.length_append, List.length_map,
      List.length_nil] <;> omega

end DeciNSSE.LowerBound
