import Feit.GeneralLinearDiagonalSchemeR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The actual full diagonal torus is a closed subgroup scheme of the
represented general linear group. Both positive and negative coordinate
monomials come from entries of the universal matrix and its inverse.
No maximality or projective quotient recognition is assumed. -/
noncomputable section
open scoped BigOperators Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalClosedImmersionR12
open GeneralLinearCoordinateAlgebraR6 GeneralLinearDiagonalHopfR6
open GeneralLinearDiagonalSchemeR6 IntegerWeightHopfCoordinatesR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

theorem coordinate_mem_range (i : I) :
    coordinate K I i ∈ (diagonalPullback K I).range := by
  apply (AlgHom.mem_range _).mpr
  exact ⟨entry K I i i, by rw [diagonalPullback_entry, if_pos rfl]⟩

theorem inverseCoordinate_mem_range (i : I) :
    inverseCoordinate K I i ∈ (diagonalPullback K I).range := by
  apply (AlgHom.mem_range _).mpr
  refine ⟨((universal K I)⁻¹).val i i, ?_⟩
  have h := congrArg (fun g : Matrix.GeneralLinearGroup I (CoordinateAlgebra K I) => g⁻¹)
    (toMatrix_fromMatrix K I (diagonalCoordinates K I))
  change (Matrix.GeneralLinearGroup.map (diagonalPullback K I).toRingHom
    (universal K I))⁻¹ = (diagonalCoordinates K I)⁻¹ at h
  rw [← map_inv] at h
  have he := congrArg (fun g : Matrix.GeneralLinearGroup I (CoordinateAlgebra K I) =>
    g.val i i) h
  change diagonalPullback K I (((universal K I)⁻¹).val i i) =
    Matrix.diagonal (inverseCoordinate K I) i i at he
  simpa only [Matrix.diagonal_apply_eq] using he

theorem coordinate_integer_mem_range (i : I) (z : ℤ) :
    (AddMonoidAlgebra.single (Pi.single i z) 1 : CoordinateAlgebra K I) ∈
      (diagonalPullback K I).range := by
  cases z with
  | ofNat n =>
    change (AddMonoidAlgebra.single (Pi.single i (n : ℤ)) 1 : CoordinateAlgebra K I) ∈
      (diagonalPullback K I).range
    have he : n • basisExponent I i = Pi.single i (n : ℤ) := by
      ext j
      by_cases h : i = j
      · subst j; simp [basisExponent]
      · simp [basisExponent, Pi.single_apply, h, Ne.symm h]
    simpa only [coordinate, AddMonoidAlgebra.single_pow, one_pow, he] using
      (diagonalPullback K I).range.pow_mem (coordinate_mem_range K I i) n
  | negSucc n =>
    have he : (n + 1) • (-basisExponent I i) = Pi.single i (Int.negSucc n) := by
      ext j
      by_cases h : i = j
      · subst j; simp [basisExponent, Int.negSucc_eq, nsmul_eq_mul]
      · simp [basisExponent, Pi.single_apply, h, Ne.symm h]
    simpa only [inverseCoordinate, AddMonoidAlgebra.single_pow, one_pow, he] using
      (diagonalPullback K I).range.pow_mem (inverseCoordinate_mem_range K I i) (n + 1)

theorem monomial_mem_range (a : I → ℤ) :
    (AddMonoidAlgebra.single a 1 : CoordinateAlgebra K I) ∈
      (diagonalPullback K I).range := by
  have hp : (∏ i, (AddMonoidAlgebra.single (Pi.single i (a i)) 1 :
      CoordinateAlgebra K I)) ∈ (diagonalPullback K I).range :=
    (diagonalPullback K I).range.prod_mem
      (fun i _ => coordinate_integer_mem_range K I i (a i))
  simpa only [AddMonoidAlgebra.prod_single, Finset.univ_sum_single,
    Finset.prod_const_one] using hp

theorem diagonalPullback_surjective : Function.Surjective (diagonalPullback K I) := by
  intro f
  apply (AlgHom.mem_range _).mp
  refine AddMonoidAlgebra.induction_on f (fun a => ?_)
    (fun x y hx hy => (diagonalPullback K I).range.add_mem hx hy)
    (fun c x hx => (diagonalPullback K I).range.smul_mem hx c)
  change (AddMonoidAlgebra.single a 1 : CoordinateAlgebra K I) ∈
    (diagonalPullback K I).range
  exact monomial_mem_range K I a

theorem diagonalEmbedding_isClosedImmersion :
    IsClosedImmersion (diagonalEmbedding K I).hom.hom.left := by
  change IsClosedImmersion
    (Spec.map (CommRingCat.ofHom (diagonalPullback K I).toRingHom))
  exact IsClosedImmersion.spec_of_surjective _ (diagonalPullback_surjective K I)

end Feit.GeneralLinearDiagonalClosedImmersionR12
