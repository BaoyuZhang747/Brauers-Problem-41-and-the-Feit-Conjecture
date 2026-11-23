import Feit.UnitaryCommonCharacterCoordinatesR6
import Feit.MultialphabetSymmetricMultiplicationR6
import Feit.SchurMonomialTriangularityInputR6

/-! The rank-zero normalized GU coordinates are the actual polynomial one.
This is proved from the empty padded determinant and the actual GU_0 Irr,
without extending a positive-rank formula input or assuming an HC identity. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.UnitaryCommonZeroCoordinatesR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCharacterCoordinatesR6
open FiniteHomogeneousSymmetricR3 FiniteJacobiTrudiR3
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open MultialphabetSymmetricMultiplicationR6 BoundedPermutationOrbitsR3

private theorem jacobi_degree_zero {N d : ℕ} (mu : Shapes N d) (hd : d=0) :
    jacobiTrudi (Fin N) ℂ (rows mu)=1 := by
  subst d
  rw [SchurMonomialTriangularityInputR6.rows_degree_zero]
  change jacobiTrudi (Fin N) ℂ (fun _ : Fin N => 0)=1
  rw [← map_jacobiTrudi (Fin N) ℤ (Int.castRingHom ℂ),
    SchurMonomialTriangularityInputR6.jacobiTrudi_zero_rows, map_one]

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (N : ℕ)

theorem basis_zero (i : Index F L N 0) :
    basis F L h hb ht N 0 i = one ℂ (orbitDegree (permutation F L N)) N := by
  apply Subtype.ext
  rw [basis,MultialphabetSchurBasisR6.basis_val,one_val]
  apply Finset.prod_eq_one
  intro o _
  have hz : (i.1.val o).val=0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (i.1.val o).isLt)
  rw [jacobi_degree_zero (i.2 o) hz,map_one]

theorem sign_zero (i : Index F L N 0) :
    sign F L p psi N 0 (Nat.zero_le _) i=1 := by
  letI := GreenAllRankActionsR6.zero_orbits_isEmpty
    (inverseFrobenius F L) (commonLevel 0)
  unfold sign FiniteDualSchurPolynomialsR3.unitarySignExponent
  rw [Finset.sum_eq_zero (fun o _ => isEmptyElim o)]
  norm_num

theorem coordinates_trivial
    (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan) :
    coordinates F K L hquad e p psi h hb ht hJordan hGU N 0 (Nat.zero_le _)
      (RankZeroCharacterFactorsR6.unitaryCharacter F K hquad) =
      one ℂ (orbitDegree (permutation F L N)) N := by
  let i := (labelEquiv F L p psi N 0 (Nat.zero_le _)).symm (zeroLabel F L)
  have hc := coordinates_character F K L hquad e p psi h hb ht hJordan hGU
    N 0 (Nat.zero_le _) hsep i
  rw [sign_zero,basis_zero,one_smul] at hc
  have hr : character F K L hquad e p psi h hb hJordan hGU N 0 (Nat.zero_le _) i =
      RankZeroCharacterFactorsR6.unitaryCharacter F K hquad :=
    GreenAllRankCharactersR6.unitaryFull_zero h hb hJordan hGU F K L hquad e _
  rw [hr] at hc
  exact hc

end Feit.UnitaryCommonZeroCoordinatesR6
