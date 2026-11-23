import Feit.CarterGammaExtremeBasisR17
import Feit.CarterGammaReflectionGenerationR17
import Feit.CarterExtremeAdaptedBaseR17

/-! A constructed rational positive simple-ray family for the actual Gamma
span, with the same original Weyl reflection subgroup and adapted ambient
bases. Real unit normalization and its scalar-extension dictionary are not
asserted by this rational construction. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaSimpleFamilyR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaInvariantFormR17
open CarterGammaReflectionGenerationR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

def reflectionSubgroup : Subgroup D.W :=
  Subgroup.closure {w | ∃ q, ∃ hq : q ∈ relativeGamma C hgeo longest J rho,
    w = chosenWeyl C hBN hroot hgeo longest J rho q hq}

include hJ in
theorem generatorSubgroup_eq (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) :
    generatorSubgroup C hBN hroot hgeo longest J rho T =
      reflectionSubgroup C hBN hroot hgeo longest J rho := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro w ⟨q, hqT, hq, rfl⟩
    exact Subgroup.subset_closure ⟨q, hq, rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro w ⟨q, hq, rfl⟩
    exact all_mem C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq

include hJ in
theorem exists_simple_family : ∃ T : Finset (X ⧸ C.rootSpan J),
    (∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho) ∧
    LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) ∧
    Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) = rootSpace C hgeo longest J rho ∧
    (∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) ∧
    (∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q) ∧
    generatorSubgroup C hBN hroot hgeo longest J rho T =
      reflectionSubgroup C hBN hroot hgeo longest J rho ∧
    (∀ a ∈ Gamma C hgeo longest J rho, relativeRoot C J a ∈ T →
      ∃ beta : P.Base, insert a J ⊆ beta.support ∧
        ∀ c ∈ Gamma C hgeo longest J rho, beta.IsPos c ↔ b.IsPos c) := by
  obtain ⟨T, hT, hlin, hspan, hgen, hext⟩ :=
    CarterGammaExtremeBasisR17.exists_positive_ray_basis C hBN hroot hgeo longest J hJ rho
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hT q hq
    exact ⟨a, ha.1, he⟩
  refine ⟨T, hT, hlin, hspan, hgen, hext,
    generatorSubgroup_eq C hBN hroot hgeo longest J hJ rho T hTall hext hgen, ?_⟩
  intro a ha hTa
  exact CarterExtremeAdaptedBaseR17.exists_adapted_base
    C hBN hroot hgeo longest J hJ rho a ha (hext _ hTa)

end Feit.CarterGammaSimpleFamilyR17
