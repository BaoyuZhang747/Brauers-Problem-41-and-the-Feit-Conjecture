import Feit.CarterGammaSimpleFamilyR17

/-! Choose one actual positive simple-ray family from the retained original
Gamma construction. Every projection refers to this single witness.
No simple-family conclusion or rational square root is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.CarterOriginalSimpleFamilyR55
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

/-- The five root-family fields used by the original Hecke application. -/
structure SimpleFamily where
  T : Finset (X ⧸ C.rootSpan J)
  hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho
  hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))
  hextreme : ∀ q ∈ T,
    ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q
  hgenerate : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho,
    NonnegativeCombination T q

/-- Select all five fields from one retained existence proof. -/
def original_simple_family : SimpleFamily C hgeo longest J rho := by
  classical
  apply Classical.choice
  obtain ⟨T, hpos, hlin, _hspan, hgen, hext, _hrest⟩ :=
    CarterGammaSimpleFamilyR17.exists_simple_family
      C hBN hroot hgeo longest J hJ rho
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hpos q hq
    exact ⟨a, ha.1, he⟩
  exact ⟨
    { T := T
      hT := hTall
      hlin := hlin
      hextreme := hext
      hgenerate := hgen }⟩

end Feit.CarterOriginalSimpleFamilyR55
