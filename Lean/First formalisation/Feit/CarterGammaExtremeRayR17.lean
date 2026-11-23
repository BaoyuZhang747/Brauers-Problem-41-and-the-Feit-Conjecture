import Feit.RootBaseQuotientFunctionalR17
import Feit.PositiveExtremeRayR17
import Feit.CarterGammaCanonicalReflectionR17
import Feit.CarterGammaPositivePartitionR16

/-! A positive extreme ray of the actual Gamma cone has no other positive
inversion ray. Extremality is finite-positive-combination extremality, not
a definition through the desired reflection-inversion conclusion. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaExtremeRayR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem exists_positive_functional : ∃ f : (X ⧸ C.rootSpan J) →ₗ[ℚ] ℚ,
    ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, 0 < f q := by
  obtain ⟨f, hf⟩ := RootBaseQuotientFunctionalR17.exists_positive_quotient_functional b J hJ
  refine ⟨f, ?_⟩
  rintro q ⟨a, ha, rfl⟩
  apply hf a ha.2
  intro hm
  exact CarterAdmissibleRelativeRootR15.gamma_relativeRoot_ne_zero
    C hgeo longest J rho a ha.1 ((Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr hm)

include hJ in
theorem inverted_mem_positive_ray (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ positiveRelativeGamma C hgeo longest J rho)
    (hn : action C hBN hroot hgeo longest J rho q hq r ∉
      positiveRelativeGamma C hgeo longest J rho) :
    ∃ s : ℚ, 0 < s ∧ r = s • q := by
  obtain ⟨f, hf⟩ := exists_positive_functional C hgeo longest J hJ rho
  have hrall : r ∈ relativeGamma C hgeo longest J rho := by
    obtain ⟨a, ha, he⟩ := hr
    exact ⟨a, ha.1, he⟩
  have hall : action C hBN hroot hgeo longest J rho q hq r ∈
      relativeGamma C hgeo longest J rho := by
    rw [← action_image C hBN hroot hgeo longest J rho q hq]
    exact ⟨r, hrall, rfl⟩
  have hneg := (CarterGammaPositivePartitionR16.neg_mem_positive_iff
    C hBN hroot hgeo longest J hJ rho _ hall).mpr hn
  apply same_ray_of_positive_sum hext f hf hr hneg
    (coroot C hBN hroot hgeo longest J rho q hq r)
  rw [action_eq_reflection, Module.reflection_apply]
  abel

include hJ in
theorem positive_of_not_same_ray (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ positiveRelativeGamma C hgeo longest J rho)
    (hne : ¬ ∃ s : ℚ, 0 < s ∧ r = s • q) :
    action C hBN hroot hgeo longest J rho q hq r ∈
      positiveRelativeGamma C hgeo longest J rho := by
  by_contra hn
  exact hne (inverted_mem_positive_ray C hBN hroot hgeo longest J hJ rho q hq hext r hr hn)

include hBN hroot hJ in
theorem wall_inversion_pos_smul (base : P.Base) (a : I)
    (ha : a ∈ Gamma C hgeo longest J rho) (hJa : insert a J ⊆ base.support)
    (hsquare : (wall C longest base J a) ^ 2 = 1)
    (hpair : pairStabilizes C J rho (wall C longest base J a))
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho)
      (relativeRoot C J a))
    (c : I) (hc : c ∈ Gamma C hgeo longest J rho) (hp : b.IsPos c)
    (hn : ¬ b.IsPos (C.act (wall C longest base J a) c)) :
    ∃ s : ℚ, 0 < s ∧ relativeRoot C J c = s • relativeRoot C J a := by
  have hq : relativeRoot C J a ∈ relativeGamma C hgeo longest J rho := ⟨a, ha, rfl⟩
  have he := action_eq_actual C hBN hroot hgeo longest J rho _ hq
    (wall C longest base J a) hpair.1
    (CarterRelativeWallNegationR16.wall_relativeRoot_neg C longest base J a
      hJa ha.1 hpair.1 hsquare)
    (CarterRelativeWallDisplacementR16.wall_relativeEquiv_sub_mem_span
      C longest base J a hJa hpair.1)
  apply inverted_mem_positive_ray C hBN hroot hgeo longest J hJ rho _ hq hext
    (relativeRoot C J c) ⟨c, ⟨hc, hp⟩, rfl⟩
  intro hpos
  rw [he, relativeEquiv_root] at hpos
  exact hn (CarterRelativePositiveSignsR15.isPos_of_mem_positiveRelativeGamma
    C hgeo longest J hJ rho _ hpos)

end Feit.CarterGammaExtremeRayR17
