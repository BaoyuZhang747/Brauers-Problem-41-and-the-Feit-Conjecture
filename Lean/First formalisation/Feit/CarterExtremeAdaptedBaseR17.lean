import Feit.CarterAdaptedBaseFromFactorizationR17
import Feit.CarterWallConjugationDescentR17

/-! An actual positive extreme Gamma ray admits an adapted ambient base.
The original Gamma witness and constructive wall descent supply all intermediate
base, square, pair and conjugation data; no factorization is an input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterExtremeAdaptedBaseR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hBN hroot hJ in
theorem exists_adapted_base (a : I) (ha : a ∈ Gamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho)
      (relativeRoot C J a)) :
    ∃ beta : P.Base, insert a J ⊆ beta.support ∧
      ∀ c ∈ Gamma C hgeo longest J rho, beta.IsPos c ↔ b.IsPos c := by
  have hapos := CarterRelativePositiveSignsR15.isPos_of_mem_positiveRelativeGamma
    C hgeo longest J hJ rho a hext.1
  obtain ⟨haJ, base, hJa, hsquare, hpair, hdegrees⟩ := ha
  obtain ⟨u, hK, hau, haK, heq, hlen⟩ :=
    CarterWallConjugationDescentR17.exists_standard_conjugate
      C longest base J hJ a haJ hJa hapos hpair.1 hsquare
  exact CarterAdaptedBaseFromFactorizationR17.exists_adapted_base
    C hBN hroot hgeo longest J (C.imageSimple u J) hJ hK rho
    base a ⟨haJ, base, hJa, hsquare, hpair, hdegrees⟩ hJa hsquare hpair hext
    u (wall C longest b (C.imageSimple u J) (C.act u a)) rfl heq hlen hau

end Feit.CarterExtremeAdaptedBaseR17
