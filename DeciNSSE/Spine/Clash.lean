import DeciNSSE.Spine.Closure
import DeciNSSE.Spine.Witness
import DeciNSSE.Spine.Events

/-! # Clashes of the four-spine extension and semantic unsafety

Every new label clash of the four-spine extension is a readiness, terminal child,
cross, or self event, and each event creates a clash. Combining this with the
witness characterization yields three equivalent descriptions of unsafe words:
top-prefix witnesses, clash-free four-spine extensions, and (under satisfiability)
event-free words.

## Main declarations

- `Spine.events_of_clash`, `Spine.clash_of_occurs`,
  `Spine.labelClash_extension_iff`, `Spine.labelClash_extension_iff_occurs`:
  clashes of the four-spine extension are clashes of `signed c ϕ` and events.
- `Spine.unsafe_iff_witness`, `Spine.unsafe_iff_not_labelClash`,
  `Spine.unsafe_iff_not_occurs`: the three descriptions of unsafe words.
-/

namespace DeciNSSE.Spine

open SignDuality Words

variable {n k : ℕ}

section ClashEvents

variable {c : Fin n → Bool} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
  {w : List (Fin n)}

/-- A bottom below a lower spine is readiness at its cut. -/
private theorem occurs_of_low_bot (hf : FlipClosed ψ) (s : Bool) {j : ℕ} (hj : j ≤ w.length)
    {v : Var (2 * k)} (hU : UAt ψ (lowerRoot X Y s) w j v) (hv : Lit.eqBot v ∈ ψ) :
    Occurs ψ X Y w := by
  cases s
  · exact Or.inl ⟨j, hj, Or.inl ⟨v, hU, hv⟩⟩
  · have hL : LAt ψ (flipV (flipV Y)) w j (flipV v) := (lAt_flip_iff hf).mpr (by simpa using hU)
    rw [flipV_flipV] at hL
    exact Or.inl ⟨j, hj, Or.inr (Or.inl ⟨flipV v, hL, hf _ hv⟩)⟩

/-- A top above an upper spine is readiness at its cut. -/
private theorem occurs_of_up_top (hf : FlipClosed ψ) (s : Bool) {j : ℕ} (hj : j ≤ w.length)
    {u : Var (2 * k)} (hL : LAt ψ (flipV (lowerRoot X Y s)) w j u) (hu : Lit.eqTop u ∈ ψ) :
    Occurs ψ X Y w := by
  cases s
  · exact occurs_of_low_bot hf false hj ((lAt_flip_iff hf).mp hL) (hf _ hu)
  · rw [lowerRoot_true, flipV_flipV] at hL
    exact Or.inl ⟨j, hj, Or.inr (Or.inl ⟨u, hL, hu⟩)⟩

/-- A bridge from `X` to `Y` ending at the terminal cut is readiness or a cross admission. -/
private theorem occurs_of_bridge_cross {j : ℕ} (hj : j ≤ w.length)
    (h : Bridge ψ X Y w w.length j) : Occurs ψ X Y w := by
  obtain ⟨a, b, d, ha, hb, hw, v, hU, hL⟩ := h
  have hp : w.drop a <+: w.drop b := prefix_of_take_eq ha hw
  rcases Nat.lt_or_ge b a with hba | hab
  · exact Or.inr (Or.inr ⟨b, a, hba, by omega, hp, Or.inl ⟨v, hL, hU⟩⟩)
  · obtain rfl : a = b := by omega
    exact Or.inl ⟨a, by omega, Or.inr (Or.inr ⟨v, hU, hL⟩)⟩

/-- A bridge from `X` to `σX` ending at the terminal cut is a self admission. -/
private theorem occurs_of_bridge_self (hf : FlipClosed ψ) (hc : SignCoherent c ψ) {j : ℕ}
    (hj : j ≤ w.length) (h : Bridge ψ X (flipV X) w j w.length) : Occurs ψ X Y w := by
  obtain ⟨a, b, d, ha, hb, hw, v, hU, hL⟩ := h
  have hp : w.drop b <+: w.drop a := prefix_of_take_eq hb hw.symm
  rcases Nat.lt_or_ge a b with hab | hba
  · exact Or.inr (Or.inr ⟨a, b, hab, by omega, hp,
      Or.inr ⟨v, hU, (lAt_flip_iff hf).mp hL⟩⟩)
  · obtain rfl : a = b := by omega
    exact (not_uAt_lAt_flip hc hU hL).elim

/-- A bridge from the terminal top `P_m` to an upper spine position is an event. -/
private theorem occurs_of_top_bridge (hf : FlipClosed ψ) (hc : SignCoherent c ψ) (s : Bool)
    {j : ℕ} (hj : j ≤ w.length)
    (h : Bridge ψ X (flipV (lowerRoot X Y s)) w w.length j) : Occurs ψ X Y w := by
  cases s
  · have h' := bridge_flip hf h
    rw [lowerRoot_false, flipV_flipV] at h'
    exact occurs_of_bridge_self hf hc hj h'
  · rw [lowerRoot_true, flipV_flipV] at h
    exact occurs_of_bridge_cross hj h

/-- A bridge from a lower spine position to the terminal bottom `Q_m` is an event. -/
private theorem occurs_of_bot_bridge (hf : FlipClosed ψ) (hc : SignCoherent c ψ) (s : Bool)
    {j : ℕ} (hj : j ≤ w.length)
    (h : Bridge ψ (lowerRoot X Y s) (flipV X) w j w.length) : Occurs ψ X Y w := by
  cases s
  · exact occurs_of_bridge_self hf hc hj h
  · have h' := bridge_flip hf h
    rw [lowerRoot_true, flipV_flipV, flipV_flipV] at h'
    exact occurs_of_bridge_cross hj h'

end ClashEvents

section Main

variable {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {X Y : Var (2 * k)} {w : List (Fin n)}

local notation "ψ" => signed c ϕ

/-- A bottom filler bounds no clash from above. -/
private theorem lower_root_ne_botFiller {u : Var (2 * (k + (2 * w.length + 2)))} {q : Bool}
    (hd : Derives (fourSpineExtension c ϕ X Y w) u (botFiller w q))
    (hu : Lit.eqTop u ∈ fourSpineExtension c ϕ X Y w ∨
      ∃ a, Lit.fLe a u ∈ fourSpineExtension c ϕ X Y w) : False := by
  obtain rfl := derives_into_source hd (source_botFiller q)
  rcases hu with hu | ⟨a, hu⟩
  · rcases mem_eqTop hu with ⟨_, -, h⟩ | h | ⟨q', h⟩
    · exact botFiller_ne_lift q _ h
    · exact botFiller_ne_lowerVar q le_rfl h
    · exact botFiller_ne_flipV_botFiller q q' h
  · rcases mem_fLe hu with ⟨_, _, -, -, h⟩ | ⟨_, _, hj, -, h⟩ | ⟨-, h⟩
    · exact botFiller_ne_lift q _ h
    · exact botFiller_ne_lowerVar q hj.le h
    · exact botFiller_ne_lowerVar q le_rfl h

/-- A top filler bounds no clash from below. -/
private theorem upper_root_ne_topFiller {v : Var (2 * (k + (2 * w.length + 2)))} {q : Bool}
    (hd : Derives (fourSpineExtension c ϕ X Y w) (flipV (botFiller w q)) v)
    (hv : Lit.eqBot v ∈ fourSpineExtension c ϕ X Y w ∨
      ∃ b, Lit.leF v b ∈ fourSpineExtension c ϕ X Y w) : False := by
  have hext : FlipClosed (fourSpineExtension c ϕ X Y w) := signed_flipClosed c _
  have hd' : Derives (fourSpineExtension c ϕ X Y w) (flipV v) (botFiller w q) := by
    simpa only [flipV_flipV] using derives_flip hext hd
  exact lower_root_ne_botFiller hd'
    (hv.imp (fun h => hext (.eqBot v) h) fun ⟨b, h⟩ => ⟨flipV ∘ b, hext (.leF v b) h⟩)

/-- Every clash of the four-spine extension is a clash of `ψ` or an event. -/
theorem events_of_clash (h : LabelClash (fourSpineExtension c ϕ X Y w)) :
    LabelClash ψ ∨ Occurs ψ X Y w := by
  have hf := signed_flipClosed c ϕ
  have hc := signed_signCoherent c ϕ
  have hext : FlipClosed (fourSpineExtension c ϕ X Y w) := signed_flipClosed c _
  have hTopF {u v : Var (2 * (k + (2 * w.length + 2)))} {b}
      (hd : Derives (fourSpineExtension c ϕ X Y w) u v)
      (hu : Lit.eqTop u ∈ fourSpineExtension c ϕ X Y w)
      (hv : Lit.leF v b ∈ fourSpineExtension c ϕ X Y w) : LabelClash ψ ∨ Occurs ψ X Y w := by
    have I := derives_inv hd
    rcases mem_eqTop hu with ⟨u', hu', rfl⟩ | rfl | ⟨q, rfl⟩
    · rcases mem_leF hv with ⟨v', b', hv', rfl, rfl⟩ | ⟨s, j, hj, -, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl ⟨v', Or.inr (Or.inl ⟨⟨u', hu', I.oo u' v' rfl rfl⟩, ⟨v', b', hv', .refl _⟩⟩)⟩
      · exact Or.inr (occurs_of_up_top hf s hj.le (I.ou s u' j hj.le rfl rfl) hu')
      · exact Or.inr (occurs_of_up_top hf true le_rfl (I.ou true u' _ le_rfl rfl rfl) hu')
    · rcases mem_leF hv with ⟨v', b', hv', rfl, rfl⟩ | ⟨s, j, hj, -, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨v', uAt_length.mp (I.lo false _ v' le_rfl rfl rfl), b', hv'⟩))
      · exact Or.inr (occurs_of_top_bridge hf hc s hj.le
          (I.lu false s _ j le_rfl hj.le rfl rfl))
      · exact Or.inr (occurs_of_top_bridge hf hc true le_rfl
          (I.lu false true _ _ le_rfl le_rfl rfl rfl))
    · exact (upper_root_ne_topFiller hd (Or.inr ⟨b, hv⟩)).elim
  obtain ⟨u, v, hd, hcl⟩ := (labelClash_iff_roots _).mp h
  rcases hcl with ⟨hu, hv⟩ | ⟨hu, b, hv⟩ | ⟨⟨a, hu⟩, hv⟩
  · have I := derives_inv hd
    rcases mem_eqTop hu with ⟨u', hu', rfl⟩ | rfl | ⟨q, rfl⟩
    · rcases mem_eqBot hv with ⟨v', hv', rfl⟩ | rfl | ⟨q, rfl⟩
      · exact Or.inl ⟨v', Or.inl ⟨⟨u', hu', I.oo u' v' rfl rfl⟩, ⟨v', hv', .refl _⟩⟩⟩
      · exact Or.inr (occurs_of_up_top hf false le_rfl (I.ou false u' _ le_rfl rfl rfl) hu')
      · exact (lower_root_ne_botFiller hd (Or.inl hu)).elim
    · rcases mem_eqBot hv with ⟨v', hv', rfl⟩ | rfl | ⟨q, rfl⟩
      · exact Or.inr (occurs_of_low_bot hf false le_rfl (I.lo false _ v' le_rfl rfl rfl) hv')
      · exact Or.inr (occurs_of_bot_bridge hf hc false le_rfl
          (I.lu false false _ _ le_rfl le_rfl rfl rfl))
      · exact (lower_root_ne_botFiller hd (Or.inl hu)).elim
    · exact (upper_root_ne_topFiller hd (Or.inl hv)).elim
  · exact hTopF hd hu hv
  · exact hTopF (derives_flip hext hd) (hext (.eqBot v) hv) (hext (.fLe a u) hu)

/-- A clash of `ψ` is a clash of the extension. -/
theorem clash_of_clash (h : LabelClash ψ) : LabelClash (fourSpineExtension c ϕ X Y w) := by
  obtain ⟨u, v, hd, hcl⟩ := (labelClash_iff_roots ψ).mp h
  refine (labelClash_iff_roots _).mpr ⟨_, _, derives_lift hd, ?_⟩
  rcases hcl with ⟨hu, hv⟩ | ⟨hu, b, hv⟩ | ⟨⟨a, hu⟩, hv⟩
  · exact Or.inl ⟨lift_mem hu, lift_mem hv⟩
  · exact Or.inr (Or.inl ⟨lift_mem hu, _, lift_mem hv⟩)
  · exact Or.inr (Or.inr ⟨⟨_, lift_mem hu⟩, lift_mem hv⟩)

/-- A clash at a position `P_j` of the spine from `X` against an upper root carrying `⊥`. -/
private theorem clash_P_bot {j : ℕ} (hj : j ≤ w.length)
    {v : Var (2 * (k + (2 * w.length + 2)))}
    (hd : Derives (fourSpineExtension c ϕ X Y w) (lowerVar c X Y w false j) v)
    (hv : Lit.eqBot v ∈ fourSpineExtension c ϕ X Y w) :
    LabelClash (fourSpineExtension c ϕ X Y w) := by
  refine (labelClash_iff_roots _).mpr ⟨_, _, hd, ?_⟩
  rcases Nat.lt_or_ge j w.length with hlt | hge
  · exact Or.inr (Or.inr ⟨⟨_, link_mem false hlt⟩, hv⟩)
  · obtain rfl : j = w.length := le_antisymm hj hge
    exact Or.inl ⟨top_mem, hv⟩

/-- A clash at a lower root carrying `⊤` against a position `Y_j` of the spine from `Y`. -/
private theorem clash_top_Y {j : ℕ} (hj : j ≤ w.length)
    {u : Var (2 * (k + (2 * w.length + 2)))}
    (hd : Derives (fourSpineExtension c ϕ X Y w) u (flipV (lowerVar c X Y w true j)))
    (hu : Lit.eqTop u ∈ fourSpineExtension c ϕ X Y w) :
    LabelClash (fourSpineExtension c ϕ X Y w) := by
  refine (labelClash_iff_roots _).mpr ⟨_, _, hd, Or.inr (Or.inl ⟨hu, ?_⟩)⟩
  rcases Nat.lt_or_ge j w.length with hlt | hge
  · exact ⟨_, flip_link_mem true hlt⟩
  · obtain rfl : j = w.length := le_antisymm hj hge
    exact ⟨_, flip_end_mem⟩

/-- Every event yields a clash of the extension. -/
theorem clash_of_occurs (h : Occurs ψ X Y w) :
    LabelClash (fourSpineExtension c ϕ X Y w) := by
  have hf := signed_flipClosed c ϕ
  have hPY {j j' : ℕ} (hj : j ≤ w.length) (hj' : j' ≤ w.length) (hB : Bridge ψ X Y w j j') :
      Derives (fourSpineExtension c ϕ X Y w) (lowerVar c X Y w false j)
        (flipV (lowerVar c X Y w true j')) :=
    derives_bridge hj hj' (by simpa using hB)
  rcases h with ⟨j, hj, ⟨v, hU, hv⟩ | ⟨u, hL, hu⟩ | ⟨v, hU, hL⟩⟩ | ⟨v, hU, b, hv⟩ |
    ⟨s, e, hse, he, hp, ⟨v, hL, hU⟩ | ⟨v, hU, hU'⟩⟩
  · exact clash_P_bot hj (derives_lowerVar_of_uAt false j hj v hU) (lift_mem hv)
  · exact clash_top_Y hj
      (derives_upperVar_of_lAt true hj (by simpa using (show LAt ψ Y w j u from hL)))
      (lift_mem hu)
  · exact clash_top_Y le_rfl (hPY le_rfl le_rfl
      ⟨j, j, w.length - j, by omega, by omega, rfl, v, hU, hL⟩) top_mem
  · exact (labelClash_iff_roots _).mpr
      ⟨_, _, derives_lowerVar_of_uAt false _ le_rfl v (uAt_length.mpr hU),
        Or.inr (Or.inl ⟨top_mem, _, lift_mem hv⟩)⟩
  · exact clash_top_Y (by omega) (hPY le_rfl (by omega)
      ⟨e, s, w.length - e, by omega, rfl, take_eq_of_prefix hp, v, hU, hL⟩) top_mem
  · have hB : Bridge ψ X (flipV X) w (s + (w.length - e)) w.length :=
      ⟨s, e, w.length - e, rfl, by omega, (take_eq_of_prefix hp).symm, v, hU,
        (lAt_flip_iff hf).mpr (by simpa using (show UAt ψ X w e (flipV v) from hU'))⟩
    exact clash_P_bot (by omega) (derives_bridge (s' := false) (by omega) le_rfl hB) bot_mem

/-- The clashes of the four-spine extension are exactly the clashes of `ψ` and the events. -/
theorem labelClash_extension_iff :
    LabelClash (fourSpineExtension c ϕ X Y w) ↔ LabelClash ψ ∨ Occurs ψ X Y w :=
  ⟨events_of_clash, fun h => h.elim clash_of_clash clash_of_occurs⟩

/-- Without a clash in `ψ`, the clashes of the four-spine extension are exactly the events. -/
theorem labelClash_extension_iff_occurs (hn : ¬ LabelClash ψ) :
    LabelClash (fourSpineExtension c ϕ X Y w) ↔ Occurs ψ X Y w := by
  rw [labelClash_extension_iff]
  exact ⟨fun h => h.resolve_left hn, Or.inr⟩

end Main

section SafetyBridge

variable {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}

/-- An unsafe word of a side is a top-prefix witness of its signed query. -/
theorem unsafe_iff_witness (θ : Side) (w : List (Fin n)) :
    Unsafe c ϕ x y θ w ↔ ∃ ρ, Sat c ρ ϕ ∧ covPrefTop w (normalized c ρ (sideQuery x y θ).1) ∧
      ¬ covPrefTop w (normalized c ρ (sideQuery x y θ).2) := by
  cases θ <;> simp only [Unsafe, sideQuery, prefTop_iff_normalize, prefBot_iff_normalize,
    normalized_sv, normalize_true, covPrefTop_dual]

/-- A word is unsafe on a side exactly when the four-spine extension of its signed
query has no label clash. No satisfiability hypothesis is needed. -/
theorem unsafe_iff_not_labelClash (θ : Side) (w : List (Fin n)) :
    Unsafe c ϕ x y θ w ↔ ¬ LabelClash
      (fourSpineExtension c ϕ (sideQuery x y θ).1 (sideQuery x y θ).2 w) :=
  (unsafe_iff_witness θ w).trans witness_iff_not_labelClash

/-- Under satisfiability, the unsafe words of a side are the words without its events. -/
theorem unsafe_iff_not_occurs (hs : Satisfiable c ϕ) (θ : Side) (w : List (Fin n)) :
    Unsafe c ϕ x y θ w ↔ ¬ SideOccurs c ϕ x y θ w := by
  rw [unsafe_iff_not_labelClash, labelClash_extension_iff_occurs (signed_not_labelClash hs)]
  rfl

end SafetyBridge

end DeciNSSE.Spine
