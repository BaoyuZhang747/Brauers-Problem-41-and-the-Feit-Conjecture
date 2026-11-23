import Feit.CarterOriginalWeylBasisR17

/-! The original induced trace character has self-pairing equal to the
cardinality of its actual pair stabilizer. This is the literal character
version of the proved endomorphism dimension count. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalCharacterPairingR17
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible ρ]
  (hcusp : Cuspidal C J ρ)

include hBN hproduct hcomm hroot pin hcusp in
theorem character_pairing_eq_card_stabilizer :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
    let R := Representation.coind (C.parabolic b J).subtype Z
    characterInnerProduct R.character R.character =
      (Nat.card {w : D.W // pairStabilizes C J ρ w} : ℂ) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact (characterInnerProduct_eq_finrank _ _).trans
    (congrArg (fun n : ℕ => (n : ℂ))
      (CarterOriginalWeylBasisR17.finrank_eq_card_stabilizer
        C hBN hproduct hcomm hroot hgeo pin J hJ ρ hcusp))

end Feit.CarterOriginalCharacterPairingR17
