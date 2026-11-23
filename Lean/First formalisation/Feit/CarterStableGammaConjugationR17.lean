import Feit.CarterActualWallWeylR17

/-! Conjugation of actual Gamma reflections only needs simple-set stability
and membership of the transported vector. This applies to field-twisted
normalizers without assuming that the normalizer fixes the original pair. -/
noncomputable section
namespace Feit.CarterStableGammaConjugationR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem chosenWeyl_conjugate_of_mem (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (w : D.W) (hw : C.imageSimple w J = J)
    (hm : relativeEquiv C J w hw q ∈ relativeGamma C hgeo longest J rho) :
    chosenWeyl C hBN hroot hgeo longest J rho (relativeEquiv C J w hw q) hm =
      w * chosenWeyl C hBN hroot hgeo longest J rho q hq * w⁻¹ := by
  let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hv := (chosen_pair C hBN hroot hgeo longest J rho q hq).1
  have he := CarterGammaReflectionCovarianceR17.relativeEquiv_conjugate C J w v hw hv
  apply CarterActualWallWeylR17.chosenWeyl_eq_actual
    C hBN hroot hgeo longest J hJ rho _ hm (w * v * w⁻¹)
    (CarterGammaReflectionCovarianceR17.stable_conjugate C J w v hw hv)
  · rw [he]
    change relativeEquiv C J w hw
      (action C hBN hroot hgeo longest J rho q hq
        ((relativeEquiv C J w hw).symm (relativeEquiv C J w hw q))) = _
    rw [LinearEquiv.symm_apply_apply, action_neg, map_neg]
  · intro x
    rw [he]
    change relativeEquiv C J w hw
      (action C hBN hroot hgeo longest J rho q hq ((relativeEquiv C J w hw).symm x)) - x ∈ _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (action_line C hBN hroot hgeo longest J rho q hq ((relativeEquiv C J w hw).symm x))
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [← map_smul, hc, map_sub, LinearEquiv.apply_symm_apply]

end Feit.CarterStableGammaConjugationR17
