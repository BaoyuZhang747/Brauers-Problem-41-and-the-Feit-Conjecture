import Feit.FinitePositiveConeExtremeR17
import Feit.CarterGammaExtremePairingR17

/-! The actual finite positive Gamma set has a finite generating family of
distinct extreme rays. Cross-coroot signs are derived from actual reflections. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaExtremeGeneratorsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 PositiveExtremeRayR17
open FinitePositiveConeGeneratorsR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem exists_extreme_generators : ∃ T : Finset (X ⧸ C.rootSpan J),
    (∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho) ∧
    (∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) ∧
    (∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q) ∧
    (∀ q ∈ T, ∀ r ∈ T, ∀ s : ℚ, 0 < s → r = s • q → r = q) ∧
    (∀ q ∈ T, ∀ r ∈ T, q ≠ r →
      ∀ hq : q ∈ relativeGamma C hgeo longest J rho,
        coroot C hBN hroot hgeo longest J rho q hq r ≤ 0) := by
  have hfin : (positiveRelativeGamma C hgeo longest J rho).Finite := by
    exact (Set.toFinite {a | a ∈ Gamma C hgeo longest J rho ∧ b.IsPos a}).image
      (relativeRoot C J)
  let S := hfin.toFinset
  have hS : (S : Set (X ⧸ C.rootSpan J)) = positiveRelativeGamma C hgeo longest J rho :=
    hfin.coe_toFinset
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest J hJ rho
  have hfS : ∀ q ∈ S, 0 < f q := by
    intro q hq
    exact hf q (hfin.mem_toFinset.mp hq)
  obtain ⟨T, hTS, hgen, hext, hdistinct⟩ :=
    FinitePositiveConeExtremeR17.exists_extreme_generators S f hfS
  have hext' : ∀ q ∈ T,
      ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q := by
    intro q hq
    simpa only [hS] using hext q hq
  refine ⟨T, ?_, ?_, hext', hdistinct, ?_⟩
  · intro q hq
    exact hfin.mem_toFinset.mp (hTS hq)
  · intro r hr
    exact hgen r (hfin.mem_toFinset.mpr hr)
  · intro q hq r hr hne hqall
    apply CarterGammaExtremePairingR17.coroot_nonpos
      C hBN hroot hgeo longest J hJ rho q hqall (hext' q hq) r (hext' r hr)
    rintro ⟨s, hs, he⟩
    exact hne (hdistinct q hq r hr s hs he).symm

end Feit.CarterGammaExtremeGeneratorsR17
