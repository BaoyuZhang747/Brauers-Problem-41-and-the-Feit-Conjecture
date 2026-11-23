import Feit.PositiveRegularSquareR13
import Feit.RationalWeightedAdjointR13
import Feit.TypeA4LongestWordAdjointR13
import Feit.TypeA4LongestWordUnitR13
import Feit.PositiveCoxeterRegularR2
import Feit.HeckeCoxeterBasisInputR2

/-! Positivity of the actual A4 longest-word square on every nonzero
scalar eigenspace. A split component supplies such a vector through its
literal component identity. The only basis assumption is the existing
reduced-word basis input; component positivity is proved, not assumed. -/
noncomputable section
open scoped TensorProduct
namespace Feit.TypeA4PositiveSquareR13
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open TypeA4LongestWordR13 TypeA4LongestWordUnitR13
open HeckeCoxeterBasisConsequencesR2 WeightedRegularSemisimplicityR2

theorem scalar_pos (hBasis : TypeABasisInput.{0}) (q : ℚ) (hq : 0 < q)
    (v : TypeA ℚ 5 q) (hv : v ≠ 0) (c : ℚ)
    (hsquare : delta q * delta q * v = c • v) : 0 < c := by
  classical
  have hu : IsUnit q := isUnit_iff_ne_zero.mpr (ne_of_gt hq)
  let B := typeABasis hBasis ℚ 5 (by decide) q hu
  letI : Finite (CoxeterMatrix.A 4).Group := typeA_finite hBasis ℚ 5 (by decide) q hu
  letI : Fintype (CoxeterMatrix.A 4).Group := Fintype.ofFinite _
  let braid := HeckeSourceParametersR2.scalar_braid_constant (CoxeterMatrix.A 4) q
  let wt := weight (fun _ => q) B.basis braid
  have hp : ∀ w, 0 < wt w :=
    weight_pos (CoxeterMatrix.A 4).toCoxeterSystem (fun _ => q) B.basis
      B.reduced_word braid (fun _ => hq)
  let j : TypeA ℚ 5 q →ₐ[ℚ] ℝ ⊗[ℚ] TypeA ℚ 5 q := Algebra.TensorProduct.includeRight
  let f : TypeA ℚ 5 q →+* Matrix (CoxeterMatrix.A 4).Group (CoxeterMatrix.A 4).Group ℝ :=
    (regularMatrix (B.basis.baseChange ℝ) (fun w => (wt w : ℝ))
      (fun w => by exact_mod_cast hp w)).toRingHom.comp j.toRingHom
  have hgen : ∀ i, star (f (simple q i)) = f (simple q i) := by
    intro i
    exact RationalWeightedAdjointR13.selfAdjoint B.basis wt hp (simple q i)
      (PositiveCoxeterRegularR2.generator_weighted_coefficient
        (CoxeterMatrix.A 4).toCoxeterSystem (fun _ => q) B.basis
        B.reduced_word braid i)
  have hself := TypeA4LongestWordAdjointR13.delta_selfAdjoint q f hgen
  have hd : IsUnit (delta q) := by
    rw [← deltaUnit_val q (ne_of_gt hq)]
    exact Units.isUnit _
  exact PositiveRegularSquareR13.rational_scalar_pos B.basis wt hp
    (delta q) hd hself v hv c hsquare

theorem component_scalar_pos (hBasis : TypeABasisInput.{0}) (q : ℚ) (hq : 0 < q)
    {J : Type*} (n : J → ℕ) (hn : ∀ j, NeZero (n j))
    (e : TypeA ℚ 5 q ≃ₐ[ℚ] Π j, Matrix (Fin (n j)) (Fin (n j)) ℚ)
    (j : J) (c : ℚ) (hsquare : e (delta q * delta q) j = c • 1) :
    0 < c := by
  classical
  letI : NeZero (n j) := hn j
  let v : TypeA ℚ 5 q := e.symm (Pi.single j 1)
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun x => e x j) h
    have hz : (1 : Matrix (Fin (n j)) (Fin (n j)) ℚ) = 0 := by
      simpa only [v, AlgEquiv.apply_symm_apply, Pi.single_eq_same, map_zero,
        Pi.zero_apply] using h'
    exact one_ne_zero hz
  apply scalar_pos hBasis q hq v hv c
  apply e.injective
  rw [map_mul, map_smul]
  simp only [v, AlgEquiv.apply_symm_apply]
  funext k
  by_cases hk : k = j
  · subst k
    simpa only [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same, mul_one] using hsquare
  · simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_of_ne hk, mul_zero, smul_zero]

end Feit.TypeA4PositiveSquareR13
