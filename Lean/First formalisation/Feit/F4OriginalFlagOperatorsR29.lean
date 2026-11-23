import Feit.F4OriginalPrincipalInterfacesR29

/-! The original F4 flag permutation, its actual complexification, and the
full Hecke action. Period, covariance, diagram intertwining and coefficient
fixedness are deductions on these carriers, not additional source inputs. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalFlagOperatorsR29
open EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open RationalSquareRootNormalizationR27

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)

def gamma : (Module.End ℂ (ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)))ˣ :=
  baseChangeUnit (Flag sigma f hr D → ℚ) (exceptionalUnit sigma f hr D)

theorem gamma_period : gamma sigma f hr D ^ (2 * f) = 1 := by
  change (Units.map (Module.End.baseChangeHom ℚ ℂ
    (Flag sigma f hr D → ℚ)).toMonoidHom (exceptionalUnit sigma f hr D)) ^ (2 * f) = 1
  have hp : exceptionalUnit sigma f hr D ^ (2 * f) = 1 :=
    G2OriginalFlagOperatorsR28.exceptional_period
      sigma f hr D.borel D.exceptional D.exceptional_mk
  rw [← map_pow, hp, map_one]

theorem gamma_covariance (g : fixed sigma (2 * f)) :
    (gamma sigma f hr D).val * complexFlag sigma f hr D g *
      (gamma sigma f hr D).inv =
        complexFlag sigma f hr D (automorphism sigma (2 * f) hr g) := by
  have h := congrArg (Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ))
    (G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
      sigma f hr D.borel D.exceptional D.exceptional_mk g)
  change Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)
      (exceptionalUnit sigma f hr D).val *
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ) (normal sigma f hr D g) *
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)
      (exceptionalUnit sigma f hr D).inv =
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)
      (normal sigma f hr D (automorphism sigma (2 * f) hr g))
  simpa only [map_mul, F4OriginalPrincipalInterfacesR29.exceptionalUnit,
    F4OriginalPrincipalInterfacesR29.normal] using h

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem coefficient_normal (s : ℂ ≃+* ℂ) (g : fixed sigma (2 * f))
    (x : ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)) :
    coefficientMap (Flag sigma f hr D → ℚ) s (complexFlag sigma f hr D g x) =
      complexFlag sigma f hr D g (coefficientMap (Flag sigma f hr D → ℚ) s x) :=
  coefficientMap_commutes _ s (normal sigma f hr D g) x

theorem coefficient_gamma (s : ℂ ≃+* ℂ)
    (x : ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)) :
    coefficientMap (Flag sigma f hr D → ℚ) s ((gamma sigma f hr D).val x) =
      (gamma sigma f hr D).val (coefficientMap (Flag sigma f hr D → ℚ) s x) :=
  coefficientMap_commutes _ s (exceptionalUnit sigma f hr D).val x

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)

theorem diagram_involution (a : Hecke f) : H.diagram (H.diagram a) = a :=
  ExceptionalFlagHeckeActionR29.diagram_involutive CoxeterMatrix.F₄
    (fun _ => (2 : ℚ) ^ f) Fin.rev H.diagram H.diagram_generator Fin.rev_rev a

theorem rational_intertwining (a : Hecke f) :
    (exceptionalUnit sigma f hr D).val * D.hecke a =
      D.hecke (H.diagram a) * (exceptionalUnit sigma f hr D).val :=
  ExceptionalFlagHeckeActionR29.exceptional_intertwines CoxeterMatrix.F₄
    (fun _ => (2 : ℚ) ^ f) sigma f D.borel D.exceptional D.kernel D.hecke
    D.generator_value Fin.rev H.diagram H.diagram_generator D.exceptional_incidence a

theorem complex_rational_intertwining (a : Hecke f) :
    (gamma sigma f hr D).val * (H.full (1 ⊗ₜ[ℚ] a)).toLinearMap =
      (H.full (1 ⊗ₜ[ℚ] H.diagram a)).toLinearMap * (gamma sigma f hr D).val := by
  rw [H.full_value, H.full_value]
  have h := congrArg (Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ))
    (rational_intertwining sigma f hr D n H a)
  change Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)
      (exceptionalUnit sigma f hr D).val *
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ) (D.hecke a) =
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ) (D.hecke (H.diagram a)) *
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)
      (exceptionalUnit sigma f hr D).val
  simpa only [map_mul] using h

theorem coefficient_rational_action (s : ℂ ≃+* ℂ) :
    RationalHeckeSemilinearR2.FixesRationalAction (complexFlag sigma f hr D) H.full s
      (coefficientMap (Flag sigma f hr D → ℚ) s) := by
  intro a x
  change coefficientMap (Flag sigma f hr D → ℚ) s
    ((H.full (1 ⊗ₜ[ℚ] a)).toLinearMap
      ((coefficientMap (Flag sigma f hr D → ℚ) s).symm x)) =
        (H.full (1 ⊗ₜ[ℚ] a)).toLinearMap x
  rw [H.full_value]
  change coefficientMap (Flag sigma f hr D → ℚ) s
      ((D.hecke a).baseChange ℂ ((coefficientMap (Flag sigma f hr D → ℚ) s).symm x)) =
    (D.hecke a).baseChange ℂ x
  rw [coefficientMap_commutes]
  exact congrArg ((D.hecke a).baseChange ℂ)
    ((coefficientMap (Flag sigma f hr D → ℚ) s).apply_symm_apply x)

def tensorDiagram : ℂ ⊗[ℚ] Hecke f ≃ₐ[ℂ] ℂ ⊗[ℚ] Hecke f :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) H.diagram

theorem full_tmul (c : ℂ) (a : Hecke f) :
    (H.full (c ⊗ₜ[ℚ] a)).toLinearMap =
      c • Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ) (D.hecke a) := by
  have ht : c ⊗ₜ[ℚ] a = c • (1 ⊗ₜ[ℚ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]
  change c • (H.full (1 ⊗ₜ[ℚ] a)).toLinearMap = _
  rw [H.full_value]

theorem full_intertwining (a : ℂ ⊗[ℚ] Hecke f) :
    (gamma sigma f hr D).val * (H.full a).toLinearMap =
      (H.full (tensorDiagram sigma f hr D n H a)).toLinearMap *
        (gamma sigma f hr D).val := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add]
      change _ * ((H.full a).toLinearMap + (H.full b).toLinearMap) =
        ((H.full (tensorDiagram sigma f hr D n H a)).toLinearMap +
          (H.full (tensorDiagram sigma f hr D n H b)).toLinearMap) * _
      rw [mul_add, add_mul, ha, hb]
  | tmul c a =>
      have ht : tensorDiagram sigma f hr D n H (c ⊗ₜ[ℚ] a) =
          c ⊗ₜ[ℚ] H.diagram a := rfl
      rw [ht, full_tmul, full_tmul]
      have h := complex_rational_intertwining sigma f hr D n H a
      rw [H.full_value, H.full_value] at h
      rw [mul_smul_comm, smul_mul_assoc, h]

end Feit.F4OriginalFlagOperatorsR29
