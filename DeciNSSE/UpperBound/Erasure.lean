import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Infix
import DeciNSSE.Reader.Hierarchy.Derived

/-! # Erasing loops on a shared path

Each retained letter stores the erased gap immediately preceding it. Erasure is valid when
that gap fixes the incoming core state. Bounding the size of the transition monoid
(`ActionBound`) bounds the number of chunks needed for every segment simultaneously across
all entering cores.

## Main declarations

- `UpperBound.ActionBound`: bound on the number of core-state transformations induced by words.
- `UpperBound.Path.exists_compression`: shortens one segment with its last letter pinned.
- `UpperBound.Path.label_cut`: preserves shifted-block labels at chunk boundaries.
-/

namespace DeciNSSE.UpperBound

open Hierarchy

variable {Γ C : Type*}

/-- At most `K` distinct functions on the cores are induced by words. -/
def ActionBound (D : TransitionReader Γ C) (K : ℕ) : Prop :=
  ∃ A : Finset (C → C), A.card ≤ K ∧ ∀ w : List Γ, (fun q => D.dfa.evalFrom q w) ∈ A

theorem ActionBound.mono {D : TransitionReader Γ C} {K K' : ℕ} (h : ActionBound D K)
    (hle : K ≤ K') : ActionBound D K' := by
  obtain ⟨A, ha, hw⟩ := h
  exact ⟨A, ha.trans hle, hw⟩

namespace Path

/-- A gap and the retained letter immediately after it. -/
abbrev Chunk (Γ : Type*) := List Γ × Γ

/-- Reconstruct the original word by inserting each erased gap before its retained letter. -/
def original (p : List (Chunk Γ)) : List Γ := p.flatMap fun (u, a) => u ++ [a]

/-- Read the retained letter of each chunk in order. -/
def letters (p : List (Chunk Γ)) : List Γ := p.map Prod.snd

@[simp] theorem original_append (p r : List (Chunk Γ)) :
    original (p ++ r) = original p ++ original r := List.flatMap_append

@[simp] theorem letters_append (p r : List (Chunk Γ)) :
    letters (p ++ r) = letters p ++ letters r := List.map_append

@[simp] theorem length_letters (p : List (Chunk Γ)) : (letters p).length = p.length :=
  List.length_map _

@[simp] theorem letters_nil_iff (p : List (Chunk Γ)) : letters p = [] ↔ p = [] :=
  List.map_eq_nil_iff

theorem sublist (p : List (Chunk Γ)) : (letters p).Sublist (original p) := by
  induction p with
  | nil => rfl
  | cons z p ih => exact (List.sublist_append_right z.1 [z.2]).append ih

theorem last_eq (p : List (Chunk Γ)) : (letters p).getLast? = (original p).getLast? := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p z _ => simp [letters, original, ← List.append_assoc]

/-- Every erased gap is a loop at the point where it is erased. -/
def Valid (D : TransitionReader Γ C) (q : C) : List (Chunk Γ) → Prop
  | [] => True
  | (g, a) :: p => D.dfa.evalFrom q g = q ∧ Valid D (D.step q a) p

variable {D : TransitionReader Γ C}

theorem valid_append {p r : List (Chunk Γ)} {q : C} :
    Valid D q (p ++ r) ↔ Valid D q p ∧ Valid D (D.dfa.evalFrom q (letters p)) r := by
  induction p generalizing q with
  | nil => simp [Valid, letters]
  | cons z p ih =>
    simp only [List.cons_append, Valid, letters, List.map_cons, DFA.evalFrom_cons, ih, and_assoc]
    rfl

theorem eval_eq {p : List (Chunk Γ)} {q : C} (h : Valid D q p) :
    D.dfa.evalFrom q (original p) = D.dfa.evalFrom q (letters p) := by
  induction p generalizing q with
  | nil => rfl
  | cons z p ih =>
    simp only [original, List.flatMap_cons, List.append_assoc, List.singleton_append,
      DFA.evalFrom_of_append, h.1, DFA.evalFrom_cons, letters, List.map_cons]
    exact ih h.2

private theorem compress_to_last (D : TransitionReader Γ C) (A : Finset (C → C))
    (F : C → C) (u : List Γ) (z : Γ)
    (visit : ∀ v, v <+: u → (fun q => D.dfa.evalFrom (F q) v) ∈ A) :
    ∃ p : List (Chunk Γ), original p = u ++ [z] ∧
      p.length ≤ A.card ∧ ∀ q, Valid D (F q) p := by
  classical
  let loops := u.inits.toFinset.filter fun v => ∀ q, D.dfa.evalFrom (F q) v = F q
  have he : [] ∈ loops := by simp [loops]
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image loops List.length ⟨_, he⟩
  obtain ⟨hgu, hgF⟩ : g <+: u ∧ ∀ q, D.dfa.evalFrom (F q) g = F q := by
    simpa [loops] using hg
  have hF : F ∈ A := by simpa using visit [] List.nil_prefix
  obtain ⟨r, hr⟩ := hgu
  cases r with
  | nil =>
    refine ⟨[(g, z)], by simpa [original] using congrArg (· ++ [z]) hr, ?_,
      fun q => ⟨hgF q, trivial⟩⟩
    simpa using Finset.card_pos.mpr ⟨_, hF⟩
  | cons a r =>
    have hvis (v) (hv : v <+: r) :
        (fun q => D.dfa.evalFrom (D.step (F q) a) v) ∈ A.erase F := by
      have hp : g ++ a :: v <+: u := by
        obtain ⟨s, hs⟩ := hv
        exact ⟨s, by simp [List.append_assoc, hs, hr]⟩
      have hact : (fun q => D.dfa.evalFrom (F q) (g ++ a :: v)) =
          (fun q => D.dfa.evalFrom (D.step (F q) a) v) := by
        funext q; rw [DFA.evalFrom_of_append, hgF, DFA.evalFrom_cons]; rfl
      rw [← hact, Finset.mem_erase]
      refine ⟨fun h => ?_, visit _ hp⟩
      have hm : g ++ a :: v ∈ loops := by
        simpa [loops, funext_iff] using And.intro hp (congrFun h)
      have := hmax _ hm
      simp at this
    obtain ⟨p, htext, hlen, hvalid⟩ :=
      compress_to_last D (A.erase F) (fun q => D.step (F q) a) r z hvis
    refine ⟨(g, a) :: p, ?_, ?_, fun q => ⟨hgF q, hvalid q⟩⟩
    · change (g ++ [a]) ++ original p = _
      simp [htext, ← hr, List.append_assoc]
    · rw [Finset.card_erase_of_mem hF] at hlen
      have := Finset.card_pos.mpr ⟨_, hF⟩
      simp; omega
termination_by A.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hF

/-- Every segment has a representation by at most `K` chunks valid at every entering core,
where `K` bounds word actions. -/
theorem exists_compression (D : TransitionReader Γ C) {K : ℕ} (hK : ActionBound D K) (s : List Γ) :
    ∃ p : List (Chunk Γ), original p = s ∧ p.length ≤ K ∧ ∀ q, Valid D q p := by
  rcases List.eq_nil_or_concat s with rfl | ⟨u, z, rfl⟩
  · exact ⟨[], rfl, Nat.zero_le _, fun _ => trivial⟩
  obtain ⟨A, hcard, ha⟩ := hK
  obtain ⟨p, hp, hl, hv⟩ := compress_to_last D A id u z (fun v _ => ha v)
  exact ⟨p, by simpa [List.concat_eq_append] using hp, hl.trans hcard, hv⟩

private def entry (D : TransitionReader Γ C) (ℓ : Γ) : Option C → C
  | none => D.start
  | some q => D.step q ℓ

private theorem exitCore_eq (D : TransitionReader Γ C) (ℓ : Γ) (q : Option C) (s : List Γ) :
    exitCore D ℓ q s = D.dfa.evalFrom (entry D ℓ q) s := by cases q <;> rfl

/-- A path valid at every entry gives the same shifted-block exit before and after erasure. -/
theorem exit_eq (ℓ : Γ) (q : Option C) {p : List (Chunk Γ)} (h : ∀ c, Valid D c p) :
    exitCore D ℓ q (letters p) = exitCore D ℓ q (original p) := by
  rw [exitCore_eq, exitCore_eq, eval_eq (h _)]

/-- At a cut between chunks, the retained and original blocks carry the same shifted label. -/
theorem label_cut (ℓ : Γ) (q : Option C) (p r : List (Chunk Γ))
    (h : ∀ c, Valid D c (p ++ r)) :
    shiftedLabel D ℓ q (letters (p ++ r)) (letters p).length =
      shiftedLabel D ℓ q (original (p ++ r)) (original p).length := by
  rw [letters_append, original_append, shiftedLabel_append_le D ℓ q _ _ le_rfl,
    shiftedLabel_append_le D ℓ q _ _ le_rfl]
  obtain rfl | ⟨p, ⟨g, a⟩, rfl⟩ := List.eq_nil_or_concat p
  · rfl
  · have hv := (valid_append.mp (h (entry D ℓ q))).1
    rw [List.concat_eq_append] at hv
    obtain ⟨hv, hg, _⟩ := valid_append.mp hv
    simp only [List.concat_eq_append, letters_append, original_append]
    rw [show letters [(g, a)] = [a] from rfl, show original [(g, a)] = g ++ [a] by simp [original],
      ← List.append_assoc, List.length_append, List.length_append, List.length_singleton,
      shiftedLabel_snoc_last, shiftedLabel_snoc_last, exitCore_eq, exitCore_eq,
      DFA.evalFrom_of_append, eval_eq hv, hg]

end Path

end DeciNSSE.UpperBound
