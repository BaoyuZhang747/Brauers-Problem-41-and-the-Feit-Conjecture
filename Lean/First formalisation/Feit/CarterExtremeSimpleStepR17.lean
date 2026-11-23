import Feit.CarterGammaExtremeRayR17
import Feit.CarterPairGammaActionR16

/-! A positive inverse image of an actual extreme Gamma ray discharges the
root-sign condition for a left simple step. Positivity along a ray follows
from the actual quotient functional and positive/negative partition. -/
noncomputable section
open scoped Classical
namespace Feit.CarterExtremeSimpleStepR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterArbitraryMovingThetaR15 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hBN hroot hJ in
theorem positive_of_positive_smul (q r : X ⧸ C.rootSpan J)
    (hq : q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hr : r ∈ relativeGamma C hgeo longest J rho)
    (s : ℚ) (hs : 0 < s) (he : r = s • q) :
    r ∈ positiveRelativeGamma C hgeo longest J rho := by
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest J hJ rho
  have hp : 0 < f r := by
    rw [he, map_smul, smul_eq_mul]
    exact mul_pos hs (hf q hq)
  by_contra hn
  have hn' := hf (-r) ((CarterGammaPositivePartitionR16.neg_mem_positive_iff
    C hBN hroot hgeo longest J hJ rho r hr).mpr hn)
  rw [map_neg] at hn'
  linarith

include hJ in
theorem inverse_root_positive (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (v : D.W) (hv : pairStabilizes C J rho v)
    (hpos : (relativeEquiv C J v hv.1).symm q ∈
      positiveRelativeGamma C hgeo longest J rho)
    (beta : I) (hbeta : beta ∈ Gamma C hgeo longest J rho)
    (hp : b.IsPos beta)
    (hn : ¬ b.IsPos (C.act (chosenWeyl C hBN hroot hgeo longest J rho q hq) beta)) :
    b.IsPos (C.act v⁻¹ beta) := by
  obtain ⟨s, hs, hrel⟩ := CarterGammaExtremeRayR17.inverted_mem_positive_ray
    C hBN hroot hgeo longest J hJ rho q hq hext (relativeRoot C J beta)
    ⟨beta, ⟨hbeta, hp⟩, rfl⟩ (by
      intro hh
      apply hn
      apply CarterRelativePositiveSignsR15.isPos_of_mem_positiveRelativeGamma
        C hgeo longest J hJ rho
      simpa only [action, relativeEquiv_root] using hh)
  have hinv : C.act v⁻¹ beta ∈ Gamma C hgeo longest J rho := by
    apply (CarterPairGammaActionR16.act_mem_iff C hBN hroot hgeo longest
      J rho v hv (C.act v⁻¹ beta)).mp
    simpa [RootCoordinates.act] using hbeta
  have hval : relativeRoot C J (C.act v⁻¹ beta) =
      (relativeEquiv C J v hv.1).symm (relativeRoot C J beta) := by
    apply (relativeEquiv C J v hv.1).injective
    rw [LinearEquiv.apply_symm_apply, relativeEquiv_root]
    simp [RootCoordinates.act]
  have he : relativeRoot C J (C.act v⁻¹ beta) =
      s • (relativeEquiv C J v hv.1).symm q := by
    rw [hval, hrel, map_smul]
  exact CarterRelativePositiveSignsR15.isPos_of_mem_positiveRelativeGamma
    C hgeo longest J hJ rho _ (positive_of_positive_smul C hBN hroot hgeo longest
      J hJ rho _ _ hpos ⟨C.act v⁻¹ beta, hinv, rfl⟩ s hs he)

include hJ in
theorem lifted_simple_step_admissible (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (v : D.W) (hv : pairStabilizes C J rho v)
    (hpos : (relativeEquiv C J v hv.1).symm q ∈
      positiveRelativeGamma C hgeo longest J rho)
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) :
    ∀ beta ∈ Gamma C hgeo longest J (transportedRho C J J (m : G)
        (inverse_levi_mem C hBN hroot J J v hv.1 m hm) rho),
      b.IsPos beta →
      ¬ b.IsPos (C.act (chosenWeyl C hBN hroot hgeo longest J rho q hq) beta) →
      b.IsPos (C.act v⁻¹ beta) := by
  rw [CarterPairPositiveSignsR16.Gamma_lift_eq_of_pair C hBN hroot hgeo longest
    J rho v hv m hm]
  intro beta hbeta hp hn
  exact inverse_root_positive C hBN hroot hgeo longest J hJ rho q hq hext
    v hv hpos beta hbeta hp hn

end Feit.CarterExtremeSimpleStepR17
