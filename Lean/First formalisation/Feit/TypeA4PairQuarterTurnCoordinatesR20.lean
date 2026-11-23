import Feit.TypeA4PairE8BasisR20
import Feit.TypeA4PairQuarterTurnR20
import Feit.TypeA4QuarterTurnWordCertificateR20
import Mathlib.Algebra.BigOperators.Pi

/-! The literal quarter-turn matrix acts on the original glued lattice.
The integer basis and coordinate equivalence are the previously constructed
ones. The checked matrix identity determines the same basis coefficients;
no lattice identification or Weyl-group membership is assumed. -/
noncomputable section
open scoped BigOperators Matrix
namespace Feit.TypeA4PairQuarterTurnCoordinatesR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueCoordinatesR20
open TypeA4LatticeCoordinatesR20 TypeA4PairQuarterTurnR20
open TypeA4PairE8BasisR20 TypeA4PairCartanCertificateR20
open TypeA4QuarterTurnWordCertificateR20

/-- The actual original basis has the prescribed row-coordinate matrix. -/
theorem basis_coordinates (a : Fin 8 → ℤ) :
    pairCoordinates (basisEquiv a).val = a ᵥ* canonicalRows := by
  let F : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 8 → ℤ) :=
    ((pairCoordinates.toAddMonoidHom.comp glued.subtype).toIntLinearMap).comp
      basisEquiv.toLinearMap
  have hs (i : Fin 8) : F (Pi.single i 1) = canonicalRows i := by
    change pairCoordinates (basisEquiv (Pi.single i 1)).val = canonicalRows i
    rw [← rootBasis_apply, rootBasis_coordinates]
  change F a = _
  rw [Matrix.vecMul_eq_sum]
  conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
  simp only [map_smul, hs]

theorem coordinate_matrix_left (a : Fin 8 → ℤ) (i : Fin 4) :
    (a ᵥ* coordinateQuarterTurnMatrix) (Fin.castAdd 4 i) =
      a (Fin.natAdd 4 i) := by
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, coordinateQuarterTurnMatrix]

theorem coordinate_matrix_right (a : Fin 8 → ℤ) (i : Fin 4) :
    (a ᵥ* coordinateQuarterTurnMatrix) (Fin.natAdd 4 i) =
      -a (Fin.castAdd 4 i) := by
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, coordinateQuarterTurnMatrix]

/-- The original pair quotient has the literal four-plus-four coordinate action. -/
theorem quarterTurn_coordinates (x : WeightPair) :
    pairCoordinates (quarterTurn x) =
      pairCoordinates x ᵥ* coordinateQuarterTurnMatrix := by
  funext i
  refine Fin.addCases (motive := fun k : Fin 8 =>
    pairCoordinates (quarterTurn x) k =
      (pairCoordinates x ᵥ* coordinateQuarterTurnMatrix) k)
    (fun j : Fin 4 => ?_) (fun j : Fin 4 => ?_) i
  · rw [pairCoordinates_left, coordinate_matrix_left, pairCoordinates_right]
    rfl
  · rw [pairCoordinates_right, coordinate_matrix_right, pairCoordinates_left]
    change coordinates (-x.1) j = -coordinates x.1 j
    exact congrFun (map_neg coordinates x.1) j

theorem gluedQuarterTurn_coordinates (x : glued) :
    pairCoordinates (gluedQuarterTurn x).val =
      pairCoordinates x.val ᵥ* coordinateQuarterTurnMatrix :=
  quarterTurn_coordinates x.val

/-- The checked matrix identity gives the actual original-basis coefficient action. -/
theorem gluedQuarterTurn_basis (a : Fin 8 → ℤ) :
    gluedQuarterTurn (basisEquiv a) =
      basisEquiv (a ᵥ* quarterTurnCoefficients) := by
  apply Subtype.ext
  apply pairCoordinates.injective
  simp only [gluedQuarterTurn_coordinates, basis_coordinates,
    Matrix.vecMul_vecMul, quarterTurn_on_canonicalRows]

theorem gluedQuarterTurn_coefficients (x : glued) :
    basisEquiv.symm (gluedQuarterTurn x) =
      basisEquiv.symm x ᵥ* quarterTurnCoefficients := by
  have h := gluedQuarterTurn_basis (basisEquiv.symm x)
  rw [basisEquiv.apply_symm_apply] at h
  have h' := congrArg basisEquiv.symm h
  simpa only [basisEquiv.symm_apply_apply] using h'

end Feit.TypeA4PairQuarterTurnCoordinatesR20
