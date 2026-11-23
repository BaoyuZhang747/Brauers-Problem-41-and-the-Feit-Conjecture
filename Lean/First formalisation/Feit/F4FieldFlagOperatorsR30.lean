import Feit.F4RationalFullActionR30
import Feit.F4OriginalFlagOperatorsR29

/-! The same rational flag permutation and Hecke action over an arbitrary
characteristic-zero field. This supplies the literal quadratic-field action
needed for the manuscript's realization, not only coefficient fixedness. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4FieldFlagOperatorsR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4RationalFullActionR30

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  (K : Type*) [Field K] [CharZero K]

def fieldGamma : (Module.End K (K ⊗[ℚ] (Flag sigma f hr D → ℚ)))ˣ :=
  Units.map (Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ)).toMonoidHom
    (exceptionalUnit sigma f hr D)

theorem fieldGamma_period : fieldGamma sigma f hr D K ^ (2 * f) = 1 := by
  change (Units.map (Module.End.baseChangeHom ℚ K
    (Flag sigma f hr D → ℚ)).toMonoidHom (exceptionalUnit sigma f hr D)) ^ (2 * f) = 1
  have hp : exceptionalUnit sigma f hr D ^ (2 * f) = 1 :=
    G2OriginalFlagOperatorsR28.exceptional_period
      sigma f hr D.borel D.exceptional D.exceptional_mk
  rw [← map_pow, hp, map_one]

theorem fieldGamma_covariance (g : fixed sigma (2 * f)) :
    (fieldGamma sigma f hr D K).val *
      IntegralReduction.baseChange (k := K) (normal sigma f hr D) g *
      (fieldGamma sigma f hr D K).inv =
    IntegralReduction.baseChange (k := K) (normal sigma f hr D)
      (automorphism sigma (2 * f) hr g) := by
  have h := congrArg (Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ))
    (G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
      sigma f hr D.borel D.exceptional D.exceptional_mk g)
  change Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ)
      (exceptionalUnit sigma f hr D).val *
    Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ) (normal sigma f hr D g) *
    Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ)
      (exceptionalUnit sigma f hr D).inv =
    Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ)
      (normal sigma f hr D (automorphism sigma (2 * f) hr g))
  simpa only [map_mul, F4OriginalPrincipalInterfacesR29.exceptionalUnit,
    F4OriginalPrincipalInterfacesR29.normal] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

def fieldDiagram : K ⊗[ℚ] Hecke f ≃ₐ[K] K ⊗[ℚ] Hecke f :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) H.diagram

include hQFull in
theorem full_tmul (c : K) (a : Hecke f) :
    (full sigma f hr D QFull K (c ⊗ₜ[ℚ] a)).toLinearMap =
      c • Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ) (D.hecke a) := by
  have ht : c ⊗ₜ[ℚ] a = c • (1 ⊗ₜ[ℚ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]
  change c • (full sigma f hr D QFull K (1 ⊗ₜ[ℚ] a)).toLinearMap = _
  rw [full_one_tmul sigma f hr D QFull hQFull K]

include hQFull in
theorem field_full_intertwining (a : K ⊗[ℚ] Hecke f) :
    (fieldGamma sigma f hr D K).val * (full sigma f hr D QFull K a).toLinearMap =
      (full sigma f hr D QFull K (fieldDiagram sigma f hr D K n H a)).toLinearMap *
        (fieldGamma sigma f hr D K).val := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add]
      change _ * ((full sigma f hr D QFull K a).toLinearMap +
          (full sigma f hr D QFull K b).toLinearMap) =
        ((full sigma f hr D QFull K (fieldDiagram sigma f hr D K n H a)).toLinearMap +
          (full sigma f hr D QFull K (fieldDiagram sigma f hr D K n H b)).toLinearMap) * _
      rw [mul_add, add_mul, ha, hb]
  | tmul c a =>
      change (fieldGamma sigma f hr D K).val *
          (full sigma f hr D QFull K (c ⊗ₜ[ℚ] a)).toLinearMap =
        (full sigma f hr D QFull K (c ⊗ₜ[ℚ] H.diagram a)).toLinearMap * _
      rw [full_tmul sigma f hr D K QFull hQFull,
        full_tmul sigma f hr D K QFull hQFull]
      have h := congrArg (Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ))
        (F4OriginalFlagOperatorsR29.rational_intertwining sigma f hr D n H a)
      simp only [map_mul] at h
      change (Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ)
          (exceptionalUnit sigma f hr D).val) * _ =
        _ * (Module.End.baseChangeHom ℚ K (Flag sigma f hr D → ℚ)
          (exceptionalUnit sigma f hr D).val)
      rw [mul_smul_comm, smul_mul_assoc, h]

end Feit.F4FieldFlagOperatorsR30
