import Feit.CarterAdmissibleLocalCoefficientR16
import Feit.CarterAdmissibleTwoConstituentsR16
import Feit.CarterAdmissibleWallLeviR16
import Feit.TwoConstituentQuadraticR16

/-! The same original coefficient-average operator on the larger Levi has
a positive quadratic at the explicit admissible base after a nonzero complex rescaling. Its parameter is
the ordered ratio of the two actual rank-one constituent degrees. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissiblePositiveQuadraticR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterAdmissibleLocalCoefficientR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support) (a : I)
  (hK : insert a J ⊆ base.support) (haJ : a ∉ J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [Representation.IsIrreducible ρ]
  (hcusp : Cuspidal C J ρ)
  (hpair : pairStabilizes C J ρ (wall C longest base J a))
  (hunequal : unequalRankOneDegrees C hgeo base J a hK ρ)
  (S : (Module.End ℂ (Fin d → ℂ))ˣ)
  (hS : ∀ (l : C.levi J) (v : Fin d → ℂ), (S : Module.End ℂ (Fin d → ℂ))
    (ρ (inverseLeviAction (C.levi J) (C.representative (wall C longest base J a))
      (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ
        (wall C longest base J a) hpair) l) v) = ρ l ((S : Module.End ℂ (Fin d → ℂ)) v))

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _
local notation "hnH" => CarterAdmissibleWallLeviR16.representative_wall_mem_levi C hBN hroot pin hproduct (standardGeometry C hgeo) longest base J a hK
local notation "R" => representation C hgeo base J a hK ρ
local notation "A" => operator C hgeo base J a hK ρ hBN hroot (wall C longest base J a) hpair hnH S hS

include hproduct hcomm pin htwo hJ haJ hcusp hunequal in
theorem exists_positive_rescaling :
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      (R).character = (fun g => χ g + ψ g) ∧
      ∃ c : ℂ, c ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
        (c • (A).toLinearMap) ^ 2 =
          ((ψ.degree : ℂ) / (χ.degree : ℂ) - 1) • (c • (A).toLinearMap) +
          ((ψ.degree : ℂ) / (χ.degree : ℂ)) • 1 := by
  have htwo' := CarterAdmissibleTwoConstituentsR16.exactly_two_admissible
    C hBN hroot hproduct hcomm hgeo longest htwo base J hJ a haJ hK
    ρ inferInstance hcusp hpair
  obtain ⟨η, ζ, _, hη, hζ, hdeg'⟩ := hunequal
  obtain ⟨χ, ψ, hdeg, hchar⟩ :=
    TwoConstituentDegreeRecognitionR16.exists_ordered_constituents
      (rankOneCharacter C hgeo base J a hK ρ) htwo' ⟨η, ζ, hdeg', hη, hζ⟩
  have hchar' : (R).character = fun g => χ g + ψ g :=
    (character C hgeo base J a hK ρ).trans hchar
  letI : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  letI : Representation.IsIrreducible ψ.realization.representation := ψ.realization.irreducible
  have hχ : χ.realization.representation.character = (χ : C.levi (insert a J) → ℂ) :=
    χ.realization_character
  have hψ : ψ.realization.representation.character = (ψ : C.levi (insert a J) → ℂ) :=
    ψ.realization_character
  have hne : χ.realization.representation.character ≠ ψ.realization.representation.character := by
    intro he
    have he' : χ = ψ := Irr.ext (fun g => congrFun (hχ.symm.trans (he.trans hψ)) g)
    exact (ne_of_lt hdeg) (congrArg Irr.degree he')
  have hsum : (R).character = fun g => χ.realization.representation.character g +
      ψ.realization.representation.character g := by
    rw [hχ, hψ]
    exact hchar'
  have hdim : Module.finrank ℂ (Fin χ.realization.degree → ℂ) <
      Module.finrank ℂ (Fin ψ.realization.degree → ℂ) := by
    simpa only [Module.finrank_fin_fun, Irr.degree] using hdeg
  have hA : (A).toLinearMap ≠ 0 := by
    intro hz
    apply operator_ne_zero C hgeo base J a hK ρ hBN hroot
      (wall C longest base J a) hpair hnH S hS hproduct pin hJ
    exact Representation.IntertwiningMap.ext hz
  have htr := operator_trace C hgeo base J a hK ρ hBN hroot
    (wall C longest base J a) hpair hnH S hS hproduct pin hJ
    (CarterAdmissibleOutsideParabolicR16.wall_ne_one C longest base J a hK haJ)
  obtain ⟨c, hc, hq, hquad⟩ := TwoConstituentQuadraticR16.exists_positive_rescaling
    R χ.realization.representation ψ.realization.representation hne hsum hdim A hA htr
  refine ⟨χ, ψ, hdeg, hchar', c, hc, ?_, ?_⟩
  · simpa only [Module.finrank_fin_fun, Irr.degree] using hq
  · simpa only [Module.finrank_fin_fun, Irr.degree] using hquad

end Feit.CarterAdmissiblePositiveQuadraticR16
