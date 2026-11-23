import Feit.F4OriginalPrincipalInterfacesR29
import Feit.RepresentationEndNaturalBaseChangeR18

/-! The authentic rational full-commutant dictionary is extended by the
already proved natural endomorphism base-change equivalence. The resulting
complex action is the existing literal flag-Hecke action. No extension of a
constituent, quadratic-field realization, or chosen involution is an input. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4RationalFullActionR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

def full (K : Type*) [Field K] [Algebra ℚ K] :
    K ⊗[ℚ] Hecke f ≃ₐ[K]
      IntertwiningMap (IntegralReduction.baseChange (k := K) (normal sigma f hr D))
        (IntegralReduction.baseChange (k := K) (normal sigma f hr D)) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) QFull).trans
    (RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv K (normal sigma f hr D))

include hQFull in
theorem full_one_tmul (K : Type*) [Field K] [Algebra ℚ K] (a : Hecke f) :
    (full sigma f hr D QFull K (1 ⊗ₜ[ℚ] a)).toLinearMap =
      Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ) (D.hecke a) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
      change RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv K
        (normal sigma f hr D) (1 ⊗ₜ[ℚ] QFull a) (c ⊗ₜ[ℚ] v) = _
      rw [RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv_tmul_apply]
      change (1 * c) ⊗ₜ[ℚ] (QFull a).toLinearMap v = c ⊗ₜ[ℚ] D.hecke a v
      rw [one_mul, hQFull]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)

include hQFull in
theorem full_complex_eq : full sigma f hr D QFull ℂ = H.full := by
  let fullC : ℂ ⊗[ℚ] Hecke f ≃ₐ[ℂ]
      IntertwiningMap (complexFlag sigma f hr D) (complexFlag sigma f hr D) :=
    full sigma f hr D QFull ℂ
  change fullC = H.full
  apply AlgEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul c a =>
      have ht : c ⊗ₜ[ℚ] a = c • (1 ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_smul, map_smul]
      congr 1
      apply IntertwiningMap.ext
      exact (full_one_tmul sigma f hr D QFull hQFull ℂ a).trans (H.full_value a).symm

end Feit.F4RationalFullActionR30
