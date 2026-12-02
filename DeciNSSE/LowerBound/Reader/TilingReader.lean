import DeciNSSE.LowerBound.Reader.Spatial
import DeciNSSE.LowerBound.Reader.Authentication
import DeciNSSE.LowerBound.Stopping.Codes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Reading a tiling in two orders

## Main declarations

- `checks_iff` specifies the regular tests on a repeated packet.
- `tokenReader_hole_iff` characterizes the holes of the token reader as repeated packets of valid grids.
- `tokenCode`, `binaryWord`, `binaryTable`, `binary_hole_iff`: fixed-width binary encoding
  via `tokenEquivFin` and `Bits.binaryCode`.
- `tilingReader`, `tilingReader_hole_iff`, `tilingReader_size` specify the binary reduction.
-/

namespace DeciNSSE.LowerBound

variable {D : Type*} {t : ℕ}

/-- A repeated packet reaches the token reader's target exactly when its master and exposed
probe records pass the order, adjacency and boundary checks. -/
theorem checks_iff [Fintype D] [DecidableEq D] (I : Square D) (e : D ≃ Fin t)
    (P : Packet (CellLetter D)) :
    (tokenReader I e).dfa.eval (copies I P) ∈ (tokenReader I e).target ↔ PacketChecks I P :=
  (Controller.final_iff I e _).trans (Controller.repeated_checks_iff I P)

/-- The token reader's holes are exactly the repeated grid packets of valid square tilings. -/
theorem tokenReader_hole_iff [DecidableEq D] (I : Square D) (e : D ≃ Fin t) (w) :
    (tokenReader I e).Hole w ↔ ∃ g, I.Valid g ∧ w = copies I (gridPacket I g) := by
  let : Fintype D := Fintype.ofEquiv (Fin t) e.symm
  have replicated (P : Packet (CellLetter D)) :
      (List.replicate (2 * I.p) P ++ [P]).flatMap Packet.render = copies I P := by
    rw [← List.replicate_succ']; simp [copies, List.flatMap_def]
  constructor
  · intro hole
    have target := ((Reader.isHole_iff ..).mp hole).1
    have final := (Controller.final_iff I e _).mp target
    obtain ⟨ps, hl, rfl⟩ := Controller.render_of_final I final
    obtain rfl | ⟨qs, P, rfl⟩ := List.eq_nil_or_concat' ps
    · simp at hl
    have len : qs.length = 2 * I.p := by simpa using hl
    obtain ⟨same, suffix⟩ := (hole_packets_iff I e qs P len final).mp hole
    have eq : qs = List.replicate (2 * I.p) P := List.eq_replicate_iff.mpr ⟨len, same⟩
    subst qs
    rw [replicated] at target ⊢
    obtain ⟨g, valid, rfl⟩ := (authenticated_iff I P).mp ⟨(checks_iff I e P).mp target, suffix⟩
    exact ⟨g, valid, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    let P := gridPacket I g
    obtain ⟨checks, suffix⟩ := (authenticated_iff I P).mpr ⟨g, hg, rfl⟩
    have final := (Controller.final_iff I e _).mp ((checks_iff I e P).mpr checks)
    change (tokenReader I e).Hole (copies I P)
    rw [← replicated P] at final ⊢
    exact (hole_packets_iff I e _ P (by simp) final).mpr
      ⟨fun _ h => List.eq_of_mem_replicate h, suffix⟩

/-- Fixed-width binary code for the token alphabet using `tokenEquivFin`. -/
def tokenCode (e : D ≃ Fin t) : FixedCode (Token (CellLetter D)) (Fin 2) :=
  let k := Nat.log2 (t + 4) + 1
  Bits.binaryCode k (Nat.succ_pos _)
    (fun a => (tokenEquivFin e a).val)
    (fun i => if h : i < t + 5 then some ((tokenEquivFin e).symm ⟨i, h⟩) else none)
    (fun a => by
      have h : t + 4 < 2 ^ k := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have ha := (tokenEquivFin e a).isLt
      omega)
    (fun i a => by
      constructor
      · intro h
        split at h
        · cases h; simp
        · cases h
      · rintro rfl
        simp)

/-- Encode every token at the same binary width, most significant bit first. -/
abbrev binaryWord (e : D ≃ Fin t) (w : List (Token (CellLetter D))) : List (Fin 2) :=
  (tokenCode e).encode w

/-- Compile a token stopping table to binary using `tokenCode`. -/
abbrev binaryTable (e : D ≃ Fin t) (M : StoppingTable (Token (CellLetter D))) :
    StoppingTable (Fin 2) :=
  (tokenCode e).decodeTable M

/-- The fixed-width token decoder uses at most `2 * (t + 4) * M.size + 1` binary states for `t`
tiles. -/
theorem binaryTable_size (e : D ≃ Fin t) (M : StoppingTable (Token (CellLetter D))) :
    (binaryTable e M).size ≤ 2 * (t + 4) * M.size + 1 := by
  have h := Nat.log2_self_le (by omega : t + 4 ≠ 0)
  rw [FixedCode.decodeTable_size]
  change M.size * (2 ^ (Nat.log2 (t + 4) + 1) - 1) + 1 ≤ _
  rw [pow_succ, Nat.mul_comm (2 * (t + 4))]
  gcongr
  omega

/-- A binary word is a hole of the compiled table exactly when it encodes a hole of the token
table. -/
theorem binary_hole_iff (e : D ≃ Fin t) (M : StoppingTable (Token (CellLetter D))) (w) :
    (binaryTable e M).Hole w ↔ ∃ u, M.Hole u ∧ w = binaryWord e u :=
  (tokenCode e).hole_iff M w

/-- Compile the square's token reader to a binary stopping table using the supplied tile
numbering. -/
def tilingReader [DecidableEq D] (I : Square D) (e : D ≃ Fin t) : StoppingTable (Fin 2) :=
  binaryTable e (tokenReader I e)

/-- Polynomial upper bound on the binary state count in the unary exponent `p`, the number `t` of
tiles, and the boundary-prefix length `r`. -/
def stateBound (p t r : ℕ) : ℕ := 65536 * (p + 1) ^ 2 * (t + 6) ^ 3 * (r + 1)

/-- The binary reader's holes are precisely the fixed-width encodings of repeated packets for
valid grids. -/
theorem tilingReader_hole_iff [DecidableEq D] (I : Square D) (e : D ≃ Fin t) (w) :
    (tilingReader I e).Hole w ↔
      ∃ g, I.Valid g ∧ w = binaryWord e (copies I (gridPacket I g)) := by
  rw [tilingReader, binary_hole_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (tokenReader_hole_iff I e u).mp hu
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, (tokenReader_hole_iff I e _).mpr ⟨g, hg, rfl⟩, rfl⟩

/-- The binary tiling reader has at most `stateBound I.p t I.initial.length` states. -/
theorem tilingReader_size [DecidableEq D] (I : Square D) (e : D ≃ Fin t) :
    (tilingReader I e).size ≤ stateBound I.p t I.initial.length := by
  apply (binaryTable_size e (tokenReader I e)).trans
  calc
    _ ≤ 2 * (t + 4) * (4096 * (I.p + 1) ^ 2 * (t + 6) ^ 2 * (I.initial.length + 1)) + 1 := by
      gcongr; exact tokenReader_size I e
    _ ≤ _ := by unfold stateBound; ring_nf; omega

end DeciNSSE.LowerBound
