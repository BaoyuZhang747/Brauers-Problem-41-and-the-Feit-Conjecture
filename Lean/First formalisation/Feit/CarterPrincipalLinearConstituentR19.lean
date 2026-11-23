import Feit.CarterPrincipalLeviLineR19
import Feit.FiniteInductionPairingR3

/-! The constructed line on the actual rank-one Levi occurs with multiplicity
one in the literal local coinduction. The original two-constituent theorem
therefore has an actual degree-one member. No local index or extension of
the source line is assumed; the torus/root-generated kernel condition remains
an explicit intermediate obligation. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalLinearConstituentR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterLocalRankOneRepresentationR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (a : I) (hK : insert a ∅ ⊆ b.support)
  (lam : C.levi ∅ →* ℂˣ)

theorem local_line_pairing (psi : C.levi (insert a ∅) →* ℂˣ)
    (hres : ∀ x : (localParabolic C b ∅ (insert a ∅)).subgroupOf
        (C.levi (insert a ∅)),
      psi x.val = lam ((hgeo.local_split b ∅ (insert a ∅)
        (Finset.empty_subset _) hK).projection (localInclusion C b ∅ (insert a ∅) x))) :
    characterInnerProduct
      (Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter psi) :
        C.levi (insert a ∅) → ℂ)
      (rankOneCharacter C hgeo b ∅ a hK (linearCharacterRepresentation lam)) = 1 := by
  let H := (localParabolic C b ∅ (insert a ∅)).subgroupOf (C.levi (insert a ∅))
  let r := localInflated C hgeo ∅ a hK (linearCharacterRepresentation lam)
  let s := linearCharacterRepresentation psi
  letI : Fintype (C.levi (insert a ∅)) := Fintype.ofFinite _
  let ell : H →* ℂˣ := lam.comp
    ((hgeo.local_split b ∅ (insert a ∅) (Finset.subset_insert a ∅) hK).projection.comp
      (localInclusion C b ∅ (insert a ∅)))
  letI : Representation.IsIrreducible r :=
    linearCharacterRepresentation_irreducible ell
  have hrs : s.comp H.subtype = r := by
    apply MonoidHom.ext
    intro x
    change (psi x.val : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ)) =
      (lam ((hgeo.local_split b ∅ (insert a ∅) (Finset.subset_insert a ∅) hK).projection
        (localInclusion C b ∅ (insert a ∅) x)) : ℂ) • 1
    rw [hres x]
  change characterInnerProduct s.character (inducedCharacterFunction H r.character) = 1
  rw [characterInnerProduct_comm, FiniteInductionPairingR3.induced_representation]
  change characterInnerProduct r.character (Representation.character (s.comp H.subtype)) = 1
  rw [hrs, characterInnerProduct_eq_finrank,
    Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)

include hBN hproduct in
theorem exists_linear_constituent
    (hkill : ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1) :
    ∃ eta : Irr (C.levi (insert a ∅)), eta.degree = 1 ∧
      characterInnerProduct (eta : C.levi (insert a ∅) → ℂ)
        (rankOneCharacter C hgeo b ∅ a hK (linearCharacterRepresentation lam)) = 1 := by
  obtain ⟨psi, _, hres⟩ :=
    CarterPrincipalLeviLineR19.exists_local_line C hBN hproduct hgeo
      (insert a ∅) hK lam hkill
  refine ⟨Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter psi), ?_, ?_⟩
  · simp only [Irr.degree_ofOrdinary, OrdinaryIrreducibleCharacter.ofLinearCharacter_degree]
  · exact local_line_pairing C hgeo a hK lam psi hres

include hBN hproduct in
theorem exists_two_with_linear (longest : StandardLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (standardWall C longest ∅ a))
    (hkill : ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1) :
    ∃ chi psi : Irr (C.levi (insert a ∅)), chi ≠ psi ∧ chi.degree = 1 ∧
      (localRepresentation C hgeo ∅ a hK (linearCharacterRepresentation lam)).character =
        fun g => chi g + psi g := by
  obtain ⟨eta, hdeg, hmult⟩ :=
    exists_linear_constituent C hgeo a hK lam hBN hproduct hkill
  have ha : a ∈ b.support := hK (Finset.mem_insert_self a ∅)
  have hcusp : Cuspidal C ∅ (linearCharacterRepresentation lam) := by
    intro K hK
    exact (Finset.not_ssubset_empty K hK).elim
  obtain ⟨chi, psi, hne, hsum⟩ :=
    htwo ∅ a ha (Finset.notMem_empty a) hK 1 (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) hcusp hpair
  have hf : rankOneCharacter C hgeo b ∅ a hK (linearCharacterRepresentation lam) =
      fun g => chi g + psi g := hsum
  have hmem := TwoConstituentDegreeRecognitionR16.eq_left_or_right_of_pairing
    chi psi eta _ hf (by rw [hmult]; exact one_ne_zero)
  rcases hmem with h | h
  · subst eta
    exact ⟨chi, psi, hne, hdeg,
      (local_character C hgeo ∅ a hK (linearCharacterRepresentation lam)).trans hf⟩
  · subst eta
    refine ⟨psi, chi, hne.symm, hdeg, ?_⟩
    simpa only [add_comm] using
      (local_character C hgeo ∅ a hK (linearCharacterRepresentation lam)).trans hf

end Feit.CarterPrincipalLinearConstituentR19
