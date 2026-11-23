import Feit.CarterGammaSimpleFamilyR17
import Feit.FiniteExtremeRayExhaustionR17

/-! The same constructed rational Gamma family exhausts the positive extreme
rays. This is a finite-cone characterization, with actual original Weyl
generation and adapted ambient bases; real unit normalization is separate. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaSimpleRaysR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaInvariantFormR17 CarterGammaSimpleFamilyR17
open CarterGammaReflectionGenerationR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem extreme_iff_generator_ray (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ positiveRelativeGamma C hgeo longest J rho) :
    ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) r ↔
      ∃ q ∈ T, ∃ s : ℚ, 0 < s ∧ r = s • q := by
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest J hJ rho
  exact FiniteExtremeRayExhaustionR17.extreme_iff_generator_positive_ray
    hT hext hr (hgen r hr) f hf

include hJ in
theorem exists_simple_ray_system : ∃ T : Finset (X ⧸ C.rootSpan J),
    (∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho) ∧
    LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) ∧
    Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) = rootSpace C hgeo longest J rho ∧
    (∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) ∧
    (∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q) ∧
    generatorSubgroup C hBN hroot hgeo longest J rho T =
      reflectionSubgroup C hBN hroot hgeo longest J rho ∧
    (∀ r ∈ positiveRelativeGamma C hgeo longest J rho,
      ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) r ↔
        ∃ q ∈ T, ∃ s : ℚ, 0 < s ∧ r = s • q) ∧
    (∀ a ∈ Gamma C hgeo longest J rho,
      ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) (relativeRoot C J a) →
      ∃ beta : P.Base, insert a J ⊆ beta.support ∧
        ∀ c ∈ Gamma C hgeo longest J rho, beta.IsPos c ↔ b.IsPos c) := by
  obtain ⟨T, hT, hlin, hspan, hgen, hext, hgroup, _hadapt⟩ :=
    exists_simple_family C hBN hroot hgeo longest J hJ rho
  refine ⟨T, hT, hlin, hspan, hgen, hext, hgroup, ?_, ?_⟩
  · intro r hr
    exact extreme_iff_generator_ray C hgeo longest J hJ rho T hT hext hgen r hr
  · intro a ha he
    exact CarterExtremeAdaptedBaseR17.exists_adapted_base
      C hBN hroot hgeo longest J hJ rho a ha he

end Feit.CarterGammaSimpleRaysR17
