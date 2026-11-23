import Feit.CarterGammaCanonicalReflectionR17

/-! The actual pair action conjugates the canonical quotient reflections.
The functional follows by uniqueness, and positive scalar changes preserve
the same action. No normalized root-system structure is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaReflectionCovarianceR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem stable_conjugate (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J) :
    C.imageSimple (w * v * w⁻¹) J = J := by
  have hi : C.imageSimple w⁻¹ J = J := by
    simpa only [hw] using CarterLongestConjugationR15.imageSimple_inv C w J
  rw [CarterAdditiveGalleryR15.imageSimple_mul,
    CarterAdditiveGalleryR15.imageSimple_mul, hi, hv, hw]

theorem relativeEquiv_conjugate (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J) :
    relativeEquiv C J (w * v * w⁻¹) (stable_conjugate C J w v hw hv) =
      relativeEquiv C J w hw * relativeEquiv C J v hv * (relativeEquiv C J w hw).symm := by
  apply LinearEquiv.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro x
  change (C.rootSpan J).mkQ ((C.rootWeyl (w * v * w⁻¹)) • x) =
    (C.rootSpan J).mkQ ((C.rootWeyl w) • ((C.rootWeyl v) • ((C.rootWeyl w⁻¹) • x)))
  simp only [map_mul, mul_smul]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)

theorem action_conjugate (w : D.W) (hp : pairStabilizes C J rho w) :
    action C hBN hroot hgeo longest J rho (relativeEquiv C J w hp.1 q)
      (CarterPairGammaActionR16.relativeGamma_mapsTo C hBN hroot hgeo longest J rho w hp hq) =
    relativeEquiv C J w hp.1 * action C hBN hroot hgeo longest J rho q hq *
      (relativeEquiv C J w hp.1).symm := by
  let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hv := (chosen_pair C hBN hroot hgeo longest J rho q hq).1
  have he := relativeEquiv_conjugate C J w v hp.1 hv
  refine (action_eq_actual C hBN hroot hgeo longest J rho _ _
    (w * v * w⁻¹) (stable_conjugate C J w v hp.1 hv) ?_ ?_).trans he
  · rw [he]
    change relativeEquiv C J w hp.1
      (action C hBN hroot hgeo longest J rho q hq
        ((relativeEquiv C J w hp.1).symm (relativeEquiv C J w hp.1 q))) = _
    rw [LinearEquiv.symm_apply_apply, action_neg, map_neg]
  · intro x
    rw [he]
    change relativeEquiv C J w hp.1
      (action C hBN hroot hgeo longest J rho q hq ((relativeEquiv C J w hp.1).symm x)) - x ∈ _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (action_line C hBN hroot hgeo longest J rho q hq ((relativeEquiv C J w hp.1).symm x))
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [← map_smul, hc, map_sub, LinearEquiv.apply_symm_apply]

theorem coroot_conjugate (w : D.W) (hp : pairStabilizes C J rho w) :
    coroot C hBN hroot hgeo longest J rho (relativeEquiv C J w hp.1 q)
      (CarterPairGammaActionR16.relativeGamma_mapsTo C hBN hroot hgeo longest J rho w hp hq) =
      (coroot C hBN hroot hgeo longest J rho q hq).comp
        (relativeEquiv C J w hp.1).symm.toLinearMap := by
  apply coroot_unique
  intro x
  rw [action_conjugate C hBN hroot hgeo longest J rho q hq w hp]
  change relativeEquiv C J w hp.1
    (action C hBN hroot hgeo longest J rho q hq ((relativeEquiv C J w hp.1).symm x)) = _
  rw [action_eq_reflection, Module.reflection_apply, map_sub, map_smul,
    LinearEquiv.apply_symm_apply]
  rfl

theorem action_eq_of_pos_smul (q' : X ⧸ C.rootSpan J)
    (hq' : q' ∈ relativeGamma C hgeo longest J rho) (c : ℚ) (hc : 0 < c)
    (heq : q' = c • q) :
    action C hBN hroot hgeo longest J rho q hq =
      action C hBN hroot hgeo longest J rho q' hq' := by
  apply action_eq_of_span_eq
  rw [heq, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (ne_of_gt hc))]

end Feit.CarterGammaReflectionCovarianceR17
