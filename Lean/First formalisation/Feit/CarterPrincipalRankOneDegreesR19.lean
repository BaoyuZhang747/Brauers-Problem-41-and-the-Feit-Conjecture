import Feit.CarterPrincipalLinearConstituentR19
import Feit.CarterRankOneLocalIndexR19
import Feit.CoinducedRadicalScalarR12

/-! Degrees of the actual principal rank-one coinduction. The local index
comes from the original two-cell count and Levi splits; the linear member
comes from the constructed Levi line. Its torus/root-generated kernel
condition remains explicit until the original coroot argument discharges it. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalRankOneDegreesR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterLocalRankOneRepresentationR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
  (a : I) (hK : insert a ∅ ⊆ b.support) (lam : C.levi ∅ →* ℂˣ)

include hBN hproduct hroot pin hG1 in
theorem local_finrank :
    Module.finrank ℂ (Representation.coindV
      ((localParabolic C b ∅ (insert a ∅)).subgroupOf (C.levi (insert a ∅))).subtype
      (localInflated C hgeo ∅ a hK (linearCharacterRepresentation lam))) =
        Fintype.card k + 1 := by
  let H := (localParabolic C b ∅ (insert a ∅)).subgroupOf (C.levi (insert a ∅))
  letI : Fintype (C.levi (insert a ∅)) := Fintype.ofFinite _
  have ha : a ∈ b.support := hK (Finset.mem_insert_self a ∅)
  have hi : H.index = Fintype.card k + 1 := by
    have hidx := CarterRankOneLocalIndexR19.local_index
      C hBN hproduct hroot pin (standardGeometry C hgeo) hG1 ⟨a, ha⟩
    exact Eq.mpr (congrArg
      (fun K : Finset I =>
        ((localParabolic C b ∅ K).subgroupOf (C.levi K)).index = Fintype.card k + 1)
      (Finset.insert_empty (a := a))) hidx
  have hd := CoinducedRadicalScalarR12.finrank_coind H
    (localInflated C hgeo ∅ a hK (linearCharacterRepresentation lam))
  have hone : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
  rw [hone, Nat.cast_one, mul_one, ← H.index_mul_card, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'), hi] at hd
  exact_mod_cast hd

include hBN hproduct hroot pin hG1 in
theorem exists_degrees (longest : StandardLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (standardWall C longest ∅ a))
    (hkill : ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1) :
    ∃ chi psi : Irr (C.levi (insert a ∅)), chi ≠ psi ∧
      chi.degree = 1 ∧ psi.degree = Fintype.card k ∧
      chi.degree < psi.degree ∧
      (psi.degree : ℚ) / (chi.degree : ℚ) = (Fintype.card k : ℚ) ∧
      (localRepresentation C hgeo ∅ a hK (linearCharacterRepresentation lam)).character =
        fun g => chi g + psi g := by
  obtain ⟨chi, psi, hne, hchi, hchar⟩ :=
    CarterPrincipalLinearConstituentR19.exists_two_with_linear
      C hgeo a hK lam hBN hproduct longest htwo hpair hkill
  have hval := congrFun hchar 1
  simp only [Representation.char_one, Irr.apply_one] at hval
  rw [local_finrank C hBN hproduct hroot pin hgeo hG1 a hK lam, hchi] at hval
  have hsum : Fintype.card k + 1 = 1 + psi.degree := by exact_mod_cast hval
  have hpsi : psi.degree = Fintype.card k := by omega
  refine ⟨chi, psi, hne, hchi, hpsi, ?_, ?_, hchar⟩
  · rw [hchi, hpsi]
    exact Fintype.one_lt_card
  · rw [hchi, hpsi, Nat.cast_one, div_one]

include hBN hproduct hroot pin hG1 in
theorem unequal_degrees (longest : StandardLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (standardWall C longest ∅ a))
    (hkill : ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1) :
    unequalRankOneDegrees C hgeo b ∅ a hK (linearCharacterRepresentation lam) := by
  obtain ⟨chi, psi, hne, _, _, hlt, _, hchar⟩ :=
    exists_degrees C hBN hproduct hroot pin hgeo hG1 a hK lam
      longest htwo hpair hkill
  have hf : rankOneCharacter C hgeo b ∅ a hK (linearCharacterRepresentation lam) =
      fun g => chi g + psi g :=
    (local_character C hgeo ∅ a hK (linearCharacterRepresentation lam)).symm.trans hchar
  have hp := sum_pairings chi psi hne
  refine ⟨chi, psi, hne, ?_, ?_, ne_of_lt hlt⟩
  · rw [hf, hp.1]
    exact one_ne_zero
  · rw [hf, hp.2]
    exact one_ne_zero

end Feit.CarterPrincipalRankOneDegreesR19
