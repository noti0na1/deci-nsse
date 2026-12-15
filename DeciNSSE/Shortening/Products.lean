import DeciNSSE.Shortening.SuffixDictionary

/-! # Weights and prefix-preserving deletions

A product is used only through the fact that equality is a congruence for concatenation.
A list of chunks records discarded words followed by retained letters. -/

namespace DeciNSSE.Shortening

open scoped List

variable {Γ M : Type*}

/-- Equality of weights is preserved on either side of a concatenation. -/
def Congruent (μ : List Γ → M) : Prop :=
  ∀ ⦃s t u v⦄, μ s = μ t → μ u = μ v → μ (s ++ u) = μ (t ++ v)

/-- At every retained letter the preceding erased gap preserves the prefix weight. -/
def Keeps (μ : List Γ → M) (w : List Γ) : Plan Γ → Prop
  | [] => True
  | (g, a) :: p => μ (w ++ g) = μ w ∧ Keeps μ (w ++ [a]) p

variable {μ : List Γ → M} {w u : List Γ} {p q : Plan Γ}

@[simp] theorem keeps_append :
    Keeps μ w (p ++ q) ↔ Keeps μ w p ∧ Keeps μ (w ++ letters p) q := by
  induction p generalizing w with
  | nil => simp [Keeps, letters]
  | cons z p ih =>
    simp [Keeps, ih, letters, and_assoc]

theorem Keeps.prepend (h : Keeps μ w p) (hc : Congruent μ) (x : List Γ) :
    Keeps μ (x ++ w) p := by
  induction p generalizing w with
  | nil => trivial
  | cons z p ih =>
    simp only [Keeps, List.append_assoc] at h ⊢
    exact ⟨hc rfl h.1, ih h.2⟩

theorem Keeps.weight (h : Keeps μ w p) (hc : Congruent μ) :
    μ (w ++ original p) = μ (w ++ letters p) := by
  induction p generalizing w with
  | nil => rfl
  | cons z p ih =>
    have hh := ih (w := w ++ [z.2]) h.2
    have ee := hc h.1 (rfl : μ (z.2 :: original p) = _)
    simp only [List.append_assoc, List.singleton_append] at ee hh
    simpa only [original, List.flatMap_cons, List.append_assoc, List.singleton_append,
      letters, List.map_cons] using ee.trans hh

theorem Keeps.whole (h : Keeps μ [] p) (hc : Congruent μ) :
    μ (original p) = μ (letters p) := by simpa using h.weight hc

/-- The prefix and suffix tests use the same embedding of cuts. -/
def Reflects (p : Plan Γ) : Prop :=
  ∀ ⦃r s⦄, r <:+ p → s <:+ p → letters r <+: letters s → original r <+: original s

private theorem pin_last (μ : List Γ → M) (hc : Congruent μ) (w : List Γ) (A : Finset M)
    (t : List Γ) (z : Γ) (visit : ∀ g, g <+: t → μ (w ++ g) ∈ A) :
    ∃ p : Plan Γ, original p = t ++ [z] ∧ p.length ≤ A.card ∧ Keeps μ w p := by
  classical
  let loops := t.inits.toFinset.filter fun g => μ (w ++ g) = μ w
  have he : [] ∈ loops := by simp [loops]
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image loops List.length ⟨_, he⟩
  obtain ⟨hp, hfix⟩ : g <+: t ∧ μ (w ++ g) = μ w := by simpa [loops] using hg
  have ha : μ w ∈ A := by simpa using visit [] List.nil_prefix
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | nil =>
    refine ⟨[(g, z)], by simp [original], ?_, hfix, trivial⟩
    simpa using Finset.card_pos.mpr ⟨_, ha⟩
  | cons a r =>
    have vis (v) (hv : v <+: r) : μ ((w ++ [a]) ++ v) ∈ A.erase (μ w) := by
      have hp : g ++ a :: v <+: g ++ a :: r := by
        obtain ⟨s, rfl⟩ := hv
        exact ⟨s, by simp⟩
      simp only [List.append_assoc, List.singleton_append, Finset.mem_erase]
      rw [← hc hfix (rfl : μ (a :: v) = _), List.append_assoc]
      refine ⟨fun h => ?_, visit _ hp⟩
      have hm : g ++ a :: v ∈ loops := by
        simpa only [loops, Finset.mem_filter, List.mem_toFinset, List.mem_inits] using
          And.intro hp h
      have := hmax _ hm
      simp only [List.length_append, List.length_cons] at this
      omega
    obtain ⟨p, op, hl, h⟩ := pin_last μ hc (w ++ [a]) (A.erase (μ w)) r z vis
    refine ⟨(g, a) :: p, ?_, ?_, hfix, h⟩
    · change (g ++ [a]) ++ original p = _
      simp [op]
    · rw [Finset.card_erase_of_mem ha] at hl
      have := Finset.card_pos.mpr ⟨_, ha⟩
      simp only [List.length_cons]
      omega
termination_by A.card
decreasing_by classical exact Finset.card_erase_lt_of_mem ha

theorem short_segment [Fintype M] (hc : Congruent μ) (w : List Γ) :
    ∃ p, original p = w ∧ p.length ≤ Fintype.card M ∧ Keeps μ [] p := by
  rcases List.eq_nil_or_concat w with rfl | ⟨t, z, rfl⟩
  · exact ⟨[], rfl, Nat.zero_le _, trivial⟩
  · rw [List.concat_eq_append]
    exact pin_last μ hc [] Finset.univ t z (by simp)

theorem Keeps.join (hc : Congruent μ) (hp : Keeps μ [] p) (hq : Keeps μ [] q) :
    Keeps μ [] (p ++ q) := by
  exact keeps_append.mpr ⟨hp, by simpa using hq.prepend hc (letters p)⟩

end DeciNSSE.Shortening
