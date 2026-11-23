import Feit.CarterOffGammaRawReverseR15
import Feit.TwoConstituentDegreeRecognitionR16
import Feit.InducedRepresentation

/-! The original larger-Levi coinduced carrier has exactly the rank-one
character in the manuscript. Its two constituent degrees are ordered from
the actual unequal-pairing witnesses, with no chosen spectral input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLocalRankOneRepresentationR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

variable (hgeo : LeviGeometry C) (J : Finset I) (a : I)
  (hK : insert a J ⊆ b.support) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

def localInflated : Representation ℂ
    ((localParabolic C b J (insert a J)).subgroupOf (C.levi (insert a J)))
    (Fin d → ℂ) :=
  ρ.comp ((hgeo.local_split b J (insert a J) (Finset.subset_insert a J) hK).projection.comp
    (localInclusion C b J (insert a J)))

def localRepresentation := Representation.coind
  ((localParabolic C b J (insert a J)).subgroupOf (C.levi (insert a J))).subtype
  (localInflated C hgeo J a hK ρ)

theorem local_character :
    (localRepresentation C hgeo J a hK ρ).character = rankOneCharacter C hgeo b J a hK ρ := by
  exact coind_character_eq_inducedCharacterFunction _ _

theorem ordered_constituents (longest : StandardLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
    (ha : a ∈ b.support) (haJ : a ∉ J) [Representation.IsIrreducible ρ]
    (hcusp : Cuspidal C J ρ)
    (hpair : pairStabilizes C J ρ (standardWall C longest J a))
    (hunequal : unequalRankOneDegrees C hgeo b J a hK ρ) :
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      (localRepresentation C hgeo J a hK ρ).character = fun g => χ g + ψ g := by
  obtain ⟨η, ζ, _, hη, hζ, hdeg⟩ := hunequal
  obtain ⟨χ, ψ, hlt, hchar⟩ :=
    TwoConstituentDegreeRecognitionR16.exists_ordered_constituents
      (rankOneCharacter C hgeo b J a hK ρ)
      (htwo J a ha haJ hK d ρ inferInstance hcusp hpair) ⟨η, ζ, hdeg, hη, hζ⟩
  exact ⟨χ, ψ, hlt, (local_character C hgeo J a hK ρ).trans hchar⟩

end Feit.CarterLocalRankOneRepresentationR16
