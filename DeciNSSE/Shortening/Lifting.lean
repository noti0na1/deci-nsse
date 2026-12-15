import DeciNSSE.Shortening.Blocks

/-! # Lifting a shortening of the block word

A deleted block contributes its shifted expansion to the gap before the next marker.
Each nonempty suffix is a block remainder followed by a marker and full blocks.
This is the only comparison alignment needed. -/

namespace DeciNSSE.Shortening

open Words
open scoped List

variable {Γ M : Type*} {μ : List Γ → M} {c : Γ}

theorem Keeps.change {p : Plan Γ} {u v : List Γ} (h : Keeps μ u p)
    (hc : Congruent μ) (he : μ u = μ v) : Keeps μ v p := by
  induction p generalizing u v with
  | nil => trivial
  | cons z p ih =>
    exact ⟨(hc he.symm rfl).trans (h.1.trans he), ih h.2 (hc he rfl)⟩

/-- Shifted blocks, followed by the retained final marker. -/
def packets (c : Γ) (f : List Γ → Plan Γ) (p : Plan (List Γ)) : Plan Γ :=
  p.flatMap (fun z => (shift c z.1, c) :: f z.2) ++ [([], c)]

variable {f : List Γ → Plan Γ} {x : List Γ} {p : Plan (List Γ)}

@[simp] theorem packets_cons (c : Γ) (f : List Γ → Plan Γ)
    (z : Chunk (List Γ)) (p : Plan (List Γ)) :
    packets c f (z :: p) = (shift c z.1, c) :: (f z.2 ++ packets c f p) := by
  simp [packets]

theorem letters_packets (c : Γ) (f : List Γ → Plan Γ) (p : Plan (List Γ)) :
    letters (packets c f p) = c :: expand c ((letters p).map (letters ∘ f)) := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rw [packets_cons]
    change c :: letters (f z.2 ++ packets c f p) = c :: expand c ((z.2 :: letters p).map _)
    rw [letters_append, ih, List.map_cons, expand_cons]
    rfl

theorem original_packets (c : Γ) (hf : ∀ x ∈ letters p, original (f x) = x) :
    original (packets c f p) = c :: expand c (original p) := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rw [packets_cons]
    change (shift c z.1 ++ [c]) ++ original (f z.2 ++ packets c f p) =
      c :: expand c ((z.1 ++ [z.2]) ++ original p)
    rw [shift_last, original_append, hf _ List.mem_cons_self,
      ih (fun _ h => hf _ (List.mem_cons_of_mem _ h)), List.append_assoc, expand_append,
      List.singleton_append, expand_cons, List.cons_append]

theorem keeps_packets (hc : Congruent μ) {w : List (List Γ)}
    (hf : ∀ x ∈ letters p, original (f x) = x ∧ Keeps μ [] (f x))
    (hk : Keeps (μ ∘ shift c) w p) : Keeps μ (shift c w) (packets c f p) := by
  induction p generalizing w with
  | nil => exact ⟨by simp, trivial⟩
  | cons z p ih =>
    obtain ⟨ho, hv⟩ := hf z.2 List.mem_cons_self
    rw [packets_cons, Keeps, keeps_append]
    refine ⟨by simpa using hk.1, by simpa using hv.prepend hc (shift c w ++ [c]), ?_⟩
    refine (ih (fun _ h => hf _ (List.mem_cons_of_mem _ h)) hk.2).change hc ?_
    rw [shift_append]
    conv_lhs => rw [← ho]
    have he := hc (rfl : μ (shift c w ++ [c]) = _) (hv.whole hc)
    simpa [shift] using he

/-- Split a nonempty suffix just before the next marker. -/
theorem split_packets {p : Plan (List Γ)} {x : List Γ} {r : Plan Γ}
    (hr : r <:+ f x ++ packets c f p) (hne : r ≠ []) :
    ∃ y ∈ x :: letters p, ∃ b, b <:+ f y ∧ ∃ t, t <:+ p ∧ r = b ++ packets c f t := by
  by_cases h : (packets c f p).length ≤ r.length
  · obtain ⟨b, he⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) hr h
    subst r
    exact ⟨x, List.mem_cons_self, b, List.suffix_append_self_iff.mp hr, p,
      List.suffix_refl _, rfl⟩
  · cases p with
    | nil =>
      have : 1 ≤ r.length := List.length_pos_of_ne_nil hne
      exact False.elim (h this)
    | cons z p =>
      rw [packets_cons] at h hr
      have hle : r.length ≤ (f z.2 ++ packets c f p).length := by
        simp only [List.length_cons] at h
        omega
      have hs := List.suffix_of_suffix_length_le hr
        ((List.suffix_cons _ _).trans (List.suffix_append _ _)) hle
      obtain ⟨y, hy, b, hb, t, ht, he⟩ := split_packets hs hne
      exact ⟨y, List.mem_cons_of_mem _ hy, b, hb, t, ht.trans (List.suffix_cons _ _), he⟩
termination_by p.length

private theorem unmap {α β : Type*} {g : α → β} {S : α → Prop} (hin :
    ∀ a, S a → ∀ b, S b → g a = g b → a = b) {v w : List α}
    (hv : ∀ a ∈ v, S a) (hw : ∀ a ∈ w, S a) (h : v.map g <+: w.map g) :
    v <+: w := by
  induction v generalizing w with
  | nil => exact List.nil_prefix
  | cons a v ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.map_cons, List.cons_prefix_cons] at h
      exact List.cons_prefix_cons.mpr ⟨hin a (hv _ List.mem_cons_self) b (hw _ List.mem_cons_self)
        h.1, ih (fun _ ha => hv _ (List.mem_cons_of_mem _ ha))
          (fun _ hb => hw _ (List.mem_cons_of_mem _ hb)) h.2⟩

theorem reflects_packets {F : Finset (Plan Γ)} (hf : Coherent F)
    (ok : ∀ y ∈ x :: letters p, f y ∈ F ∧ original (f y) = y)
    (ha : Avoids c (x :: letters p)) (hp : Reflects p) :
    Reflects (f x ++ packets c f p) := by
  intro r s hr hs he
  by_cases hr' : r = []
  · subst r; exact List.nil_prefix
  have hs' : s ≠ [] := by
    rintro rfl
    exact hr' ((letters_nil_iff _).mp (List.prefix_nil.mp he))
  obtain ⟨y, hy, u, hu, t, ht, rfl⟩ := split_packets hr hr'
  obtain ⟨z, hz, v, hv, b, hb, rfl⟩ := split_packets hs hs'
  have sub (a) (h : a ∈ x :: letters p) : (letters (f a)).Sublist a :=
    by have hh := sublist (f a); rwa [(ok a h).2] at hh
  have mem {t} (ht : t <:+ p) (a) (h : a ∈ letters t) : a ∈ x :: letters p :=
    List.mem_cons_of_mem _ ((List.IsSuffix.map Prod.snd ht).subset h)
  have avoid {t} (ht : t <:+ p) : Avoids c ((letters t).map (letters ∘ f)) := by
    intro a h
    obtain ⟨a, hx, rfl⟩ := List.mem_map.mp h
    exact fun h' => ha _ (mem ht a hx) ((sub _ (mem ht a hx)).subset h')
  have avoid' {a r} (h : a ∈ x :: letters p) (hs : r <:+ f a) : c ∉ letters r :=
    fun h' => ha _ h ((sub _ h).subset ((List.IsSuffix.map Prod.snd hs).subset h'))
  rw [letters_append, letters_packets, letters_append, letters_packets] at he
  obtain ⟨hv', hblock⟩ := (mark_prefix_iff (avoid' hy hu) (avoid' hz hv)).mp he
  have eq := hf _ (ok y hy).1 _ (ok z hz).1 _ _ hu hv hv'
  have hmap := (expand_prefix_iff (avoid ht) (avoid hb)).mp hblock
  have ih : letters t <+: letters b := by
    refine unmap (S := fun a => a ∈ x :: letters p) ?_ (mem ht) (mem hb) hmap
    intro a ha b hb he
    have h := hf _ (ok a ha).1 _ (ok b hb).1 _ _ (List.suffix_refl _) (List.suffix_refl _) he
    exact (ok a ha).2.symm.trans ((congrArg original h).trans (ok b hb).2)
  have h₁ := hp ht hb ih
  rw [original_append, original_packets c (fun a h => (ok _ (mem ht a h)).2),
    original_append, original_packets c (fun a h => (ok _ (mem hb a h)).2), eq,
    List.prefix_append_right_inj, List.cons_prefix_cons]
  exact ⟨rfl, h₁.flatMap _⟩

end DeciNSSE.Shortening
