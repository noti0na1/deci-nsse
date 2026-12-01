import DeciNSSE.Complexity.Tiling.Reduction

/-! # Checks on the tiling reduction

Tests both a one-cell grid (`p = 0`) and a 2×2 grid (`p = 1`) to exercise
address bits, carry propagation, row/column traversal, horizontal and vertical
adjacency, and multi-copy authentication.
-/

namespace DeciNSSE.Complexity.Tiling.Examples

private def square0 (left : Finset (Fin 2)) : Square (Fin 2) where
  horizontal := ∅
  vertical := ∅
  p := 0
  initial := []
  rest := Finset.univ
  left := left
  right := Finset.univ
  bottom := Finset.univ

private def hole {α : Type} [DecidableEq α] (M : StoppingTable α) (w : List α) : Bool :=
  letI : DecidableRel M.toReader.admitted := fun q r => inferInstanceAs (Decidable ((q, r) ∈ M.pairs))
  letI : DecidablePred (· ∈ M.toReader.rejected) := fun q => inferInstanceAs (Decidable (q ∈ M.target))
  letI : Decidable (M.Hole w) := inferInstanceAs (Decidable (M.toReader.IsHole w))
  decide (M.Hole w)

private def singletonChecks :=
  let I := square0 {0}
  let g : I.Grid := fun _ _ => 0
  let p := gridPacket I g
  let forged := { p with probes := [[.record, .tile 1]] }
  let e := Equiv.refl (Fin 2)
  let M := tokenReader I e
  let B := binaryTable e M
  let w := copies I p
  let bits := binaryWord e w
  (hole M w, hole M (copies I forged), hole (tokenReader (square0 ∅) e) w,
    hole B bits, hole B bits.dropLast, hole B (bits ++ [0]))

#guard singletonChecks == (true, false, false, true, false, false)

-- A 2×2 checkerboard (`p = 1`): exercises address bits, adjacency, and 3-copy authentication.
private def square1 : Square (Fin 2) where
  horizontal := {(0, 1), (1, 0)}
  vertical := {(0, 1), (1, 0)}
  p := 1
  initial := [{0}]
  rest := Finset.univ
  left := Finset.univ
  right := Finset.univ
  bottom := Finset.univ

private def twoByTwoChecks :=
  let I := square1
  let good : I.Grid := fun col row => ⟨(col.val + row.val) % 2, by omega⟩
  let badH : I.Grid := fun _ row => row
  let pGood := gridPacket I good
  let pBadH := gridPacket I badH
  let e := Equiv.refl (Fin 2)
  let M := tokenReader I e
  let wGood := copies I pGood
  let wBadH := copies I pBadH
  -- Forge copy 0 to differ from copy 2 (tests multi-copy authentication).
  let wForgedCopy := pBadH.render ++ pGood.render ++ pGood.render
  (hole M wGood, hole M wBadH, hole M wForgedCopy)

#guard twoByTwoChecks == (true, false, false)

private def constructionSizes :=
  let I : Square (Fin 0) := ⟨⟨∅, ∅⟩, 0, [], ∅, ∅, ∅, ∅⟩
  let e := Equiv.refl (Fin 0)
  let T := tokenReader I e
  let B := tilingReader I e
  let A := doubleTable (n := 2) (by decide) B
  let Z := tilingSystem (n := 2) (by decide) (fun i => i == 0) I e
  (T.size, B.size, A.size, (emit A).vars, Z.vars, Z.system.length)

#guard constructionSizes == (3, 22, 67, 202, 404, 806)

end DeciNSSE.Complexity.Tiling.Examples
