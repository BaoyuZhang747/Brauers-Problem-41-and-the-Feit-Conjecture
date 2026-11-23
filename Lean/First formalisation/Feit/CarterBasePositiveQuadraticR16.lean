import Feit.CarterAdmissiblePositiveQuadraticR16
import Feit.CarterBaseQuadraticTransferR16

/-! The actual coefficient average on the induced carrier at any admissible
base has a positive quadratic. Its parameter is the ordered actual degree
ratio; the local quadratic is proved upstream, not supplied as a premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterBasePositiveQuadraticR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15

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
local notation "hnH" => CarterAdmissibleWallLeviR16.representative_wall_mem_levi
  C hBN hroot pin hproduct (standardGeometry C hgeo) longest base J a hK
local notation "A" => CarterBaseQuadraticTransferR16.ambient C base hgeo J a hK ρ
  hBN hroot (wall C longest base J a) hpair S hS

include hproduct hcomm pin htwo hJ haJ hcusp hunequal in
theorem exists_positive_rescaling :
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      ∃ c : ℂ, c ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
        (c • (A).toLinearMap) ^ 2 =
          ((ψ.degree : ℂ) / (χ.degree : ℂ) - 1) • (c • (A).toLinearMap) +
          ((ψ.degree : ℂ) / (χ.degree : ℂ)) • 1 := by
  obtain ⟨χ, ψ, hdeg, hchar, c, hc, hq, hlocal⟩ :=
    CarterAdmissiblePositiveQuadraticR16.exists_positive_rescaling
      C hBN hproduct hcomm hroot hgeo pin longest htwo base J hJ a hK haJ
      ρ hcusp hpair hunequal S hS
  refine ⟨χ, ψ, hdeg, c, hc, hq, ?_⟩
  have h := CarterBaseQuadraticTransferR16.quadratic_transfer C base hgeo J a hK ρ
    hBN hroot (wall C longest base J a) hpair hnH S hS c
    ((ψ.degree : ℂ) / (χ.degree : ℂ)) (by simpa only [pow_two] using hlocal)
  simpa only [pow_two] using h

end Feit.CarterBasePositiveQuadraticR16
