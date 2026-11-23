import Feit.CarterSplitRootCarrierR14

/-! The actual Carter predicates depend on the original Levi character.
This allows the manuscript character relation to be used after the actual
moving-pair transport; no Gamma equality is supplied as a premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaCharacterR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C) (J : Finset I)
  {d e : ℕ} (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (τ : Representation ℂ (C.levi J) (Fin e → ℂ))
  (hχ : ∀ l : C.levi J, ρ.character l = τ.character l)

include hχ in
theorem rankOneCharacter_eq (base : P.Base) (a : I)
    (hK : insert a J ⊆ base.support) :
    rankOneCharacter C hgeo base J a hK ρ = rankOneCharacter C hgeo base J a hK τ := by
  unfold rankOneCharacter
  congr 1
  funext x
  exact hχ _

include hχ in
theorem unequalRankOneDegrees_iff (base : P.Base) (a : I)
    (hK : insert a J ⊆ base.support) :
    unequalRankOneDegrees C hgeo base J a hK ρ ↔
      unequalRankOneDegrees C hgeo base J a hK τ := by
  unfold unequalRankOneDegrees
  rw [rankOneCharacter_eq C hgeo J ρ τ hχ base a hK]

include hχ in
theorem pairStabilizes_iff (w : D.W) :
    pairStabilizes C J ρ w ↔ pairStabilizes C J τ w := by
  unfold pairStabilizes
  simp only [hχ]

include hχ in
theorem Gamma_eq : Gamma C hgeo longest J ρ = Gamma C hgeo longest J τ := by
  ext a
  simp only [Gamma, Set.mem_setOf_eq,
    pairStabilizes_iff C J ρ τ hχ,
    unequalRankOneDegrees_iff C hgeo J ρ τ hχ]

include hχ in
theorem relativeGamma_eq :
    relativeGamma C hgeo longest J ρ = relativeGamma C hgeo longest J τ := by
  unfold relativeGamma
  rw [Gamma_eq C hgeo longest J ρ τ hχ]

include hχ in
theorem positiveRelativeGamma_eq :
    positiveRelativeGamma C hgeo longest J ρ = positiveRelativeGamma C hgeo longest J τ := by
  unfold positiveRelativeGamma
  rw [Gamma_eq C hgeo longest J ρ τ hχ]

end Feit.CarterGammaCharacterR15
