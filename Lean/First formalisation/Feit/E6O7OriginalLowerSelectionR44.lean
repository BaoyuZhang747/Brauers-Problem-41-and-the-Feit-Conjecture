import Feit.E6O7OriginalLowerGroupR44
import Feit.SignedGaloisOperatorFieldR7

/-! The chosen positive-fixed-torus Levi can differ from the initial
minimal Levi. Select its lower character afresh from the universal signed
DL-series theorem (GM 3.3.22), then carry that SAME character through the
derived original subgroup embedding. GM 3.3.14 applies to the SAME
ordinary induction operator. No selected lower character, desired field
inclusion or original signed preimage is an input. Exact selected-series
membership is supplied by the preceding same-h O7 proof; the universal
ordinary DL input still requires its precise source interpretation.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLowerSelectionR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeImageNormalizerR8 E6O7SameWitnessLeviTransportR44
open E6O7OriginalLowerGroupR44 VirtualFiberProduct

variable (k : Type) [Field k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))}
  (iL : L ⟶ G) [Mono iL.hom.hom] (psi : End G) (psiL : End L)
  (gamma : Aut G) (gammaL : Aut L)
  (hL : iL ≫ psi = psiL ≫ iL)
  (hgL : iL ≫ gamma.hom = gammaL.hom ≫ iL)
  (F : End G) (h : base k ⟶ G.X) (hh : pointAut k gamma h = h) (m : ℕ)
  (hroot : ((innerHom k G h).conj psi)^m = F)
  [Finite (fixedPoints k ((Aut.toEnd G) gamma * psi^m))]
  [Finite (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m))]

theorem exists_original_lower
    (R : (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m) → cyclotomicClosure)
      →ₗ[cyclotomicClosure]
      (fixedPoints k ((Aut.toEnd G) gamma * psi^m) → cyclotomicClosure))
    (upperSeries : Set (Irr (fixedPoints k ((Aut.toEnd G) gamma * psi^m))))
    (lowerSeries : Set (Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)))) (s : ℕ)
    (hDL : ∀ xi : Irr (fixedPoints k ((Aut.toEnd G) gamma * psi^m)), xi ∈ upperSeries →
      ∃! theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)),
        theta ∈ lowerSeries ∧ ∀ x, xi x = ((-1 : cyclotomicClosure)^s * R theta.closureValue x : ℂ))
    (hGalois : ∀ theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)),
      theta ∈ lowerSeries → ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) x,
        R (fun y => tau (theta.closureValue y)) x = tau (R theta.closureValue x))
    (chi : Irr (fixedPoints k ((Aut.toEnd G) gamma * F)))
    (hchi : pullbackIrr (twistedFixedEquiv k psi F gamma h hh m hroot) chi ∈ upperSeries) :
    ∃ beta : Irr (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot).range,
      pullbackIrr (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot)
        beta ∈ lowerSeries ∧
      (∀ x, chi (twistedFixedEquiv k psi F gamma h hh m hroot x) =
        ((-1 : cyclotomicClosure)^s * R
          (pullbackIrr (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot)
            beta).closureValue x : ℂ)) ∧
      chi.field ≤ beta.field ∧
      (∀ beta' : Irr (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot).range,
        pullbackIrr (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot)
          beta' ∈ lowerSeries →
        (∀ x, chi (twistedFixedEquiv k psi F gamma h hh m hroot x) =
          ((-1 : cyclotomicClosure)^s * R
            (pullbackIrr (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot)
              beta').closureValue x : ℂ)) → beta' = beta) := by
  let eN := twistedFixedEquiv k psi F gamma h hh m hroot
  let eM := originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot
  obtain ⟨theta, htheta, hunique⟩ := hDL (pullbackIrr eN chi) hchi
  let beta := originalCharacter k iL psi psiL gamma gammaL hL hgL F h hh m hroot theta
  have hback : pullbackIrr eM beta = theta :=
    originalCharacter_back k iL psi psiL gamma gammaL hL hgL F h hh m hroot theta
  have hmem : pullbackIrr eM beta ∈ lowerSeries := by
    rw [hback]
    exact htheta.1
  have heq : ∀ x, chi (eN x) =
      ((-1 : cyclotomicClosure)^s * R (pullbackIrr eM beta).closureValue x : ℂ) := by
    rw [hback]
    simpa only [pullbackIrr_apply] using htheta.2
  have hf : chi.field ≤ beta.field := by
    have hs := SignedGaloisOperatorFieldR7.field_le R (pullbackIrr eN chi) theta s
      htheta.2 (hGalois theta htheta.1)
    change chi.field ≤ (originalCharacter k iL psi psiL gamma gammaL hL hgL F h hh m hroot theta).field
    rw [originalCharacter_field]
    simpa only [VirtualCentralizer.pullbackIrr_field] using hs
  refine ⟨beta, hmem, heq, hf, ?_⟩
  intro beta' hmem' heq'
  have hb : pullbackIrr eM beta' = theta := hunique _ ⟨hmem', by
    simpa only [pullbackIrr_apply] using heq'⟩
  apply Irr.ext
  intro x
  have hv := congrArg (fun z => z (eM.symm x)) (hb.trans hback.symm)
  simpa only [pullbackIrr_apply, MulEquiv.apply_symm_apply] using hv

end Feit.E6O7OriginalLowerSelectionR44
