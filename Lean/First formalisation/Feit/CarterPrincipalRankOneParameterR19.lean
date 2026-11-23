import Feit.CarterPrincipalRankOneDegreesR19
import Feit.CarterLocalPositiveQuadraticR16
import Feit.CarterLocalQuadraticTransferR16
import Feit.CarterWallLeviMembershipR16

/-! The actual principal rank-one degree anchor identifies the parameter
of the existing local positive quadratic, then transfers that SAME scalar
to the original ambient operator. The torus intersection kernel condition
remains explicit; no field-cardinality parameter or quadratic is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalRankOneParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterLocalRankOneRepresentationR16
open CarterCoefficientIntertwinerR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
  (a : I) (hK : insert a ∅ ⊆ b.support) (lam : C.levi ∅ →* ℂˣ)
  (hkill : ∀ t : C.levi ∅,
    (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1)

include hBN hproduct hroot pin hG1 hkill in
theorem ordered_degrees (chi psi : Irr (C.levi (insert a ∅)))
    (hlt : chi.degree < psi.degree)
    (hchar : rankOneCharacter C hgeo b ∅ a hK (linearCharacterRepresentation lam) =
      fun g => chi g + psi g) :
    chi.degree = 1 ∧ psi.degree = Fintype.card k := by
  obtain ⟨eta, heta, hmult⟩ :=
    CarterPrincipalLinearConstituentR19.exists_linear_constituent
      C hgeo a hK lam hBN hproduct hkill
  have hmem := TwoConstituentDegreeRecognitionR16.eq_left_or_right_of_pairing
    chi psi eta _ hchar (by rw [hmult]; exact one_ne_zero)
  have hchi : chi.degree = 1 := by
    rcases hmem with he | he
    · exact (congrArg Irr.degree he).symm.trans heta
    · have hpsi : psi.degree = 1 := (congrArg Irr.degree he).symm.trans heta
      have hpos := chi.degree_pos
      omega
  have hs := (local_character C hgeo ∅ a hK (linearCharacterRepresentation lam)).trans hchar
  have hv := congrFun hs 1
  simp only [Representation.char_one, Irr.apply_one] at hv
  rw [CarterPrincipalRankOneDegreesR19.local_finrank
    C hBN hproduct hroot pin hgeo hG1 a hK lam, hchi] at hv
  have hsum : Fintype.card k + 1 = 1 + psi.degree := by exact_mod_cast hv
  exact ⟨hchi, by omega⟩

variable (longest : StandardLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
    (standardWall C longest ∅ a))
  (S : (Module.End ℂ (Fin 1 → ℂ))ˣ)
  (hS : ∀ (l : C.levi ∅) (v : Fin 1 → ℂ), (S : Module.End ℂ (Fin 1 → ℂ))
    (linearCharacterRepresentation lam
      (inverseLeviAction (C.levi ∅) (C.representative (standardWall C longest ∅ a))
        (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot ∅
          (linearCharacterRepresentation lam) (standardWall C longest ∅ a) hpair) l) v) =
      linearCharacterRepresentation lam l ((S : Module.End ℂ (Fin 1 → ℂ)) v))

local notation "rho" => linearCharacterRepresentation lam
local notation "w" => standardWall C longest ∅ a

include hproduct pin hG1 htwo hkill in
theorem exists_local_q :
    ∃ hnH : C.representative w ∈ C.levi (insert a ∅),
    ∃ c : ℂ, c ≠ 0 ∧
      (c • (CarterLocalCoefficientR16.operator C hgeo ∅ a hK rho
        hBN hroot w hpair hnH S hS).toLinearMap) ^ 2 =
      ((Fintype.card k : ℂ) - 1) •
        (c • (CarterLocalCoefficientR16.operator C hgeo ∅ a hK rho
          hBN hroot w hpair hnH S hS).toLinearMap) + (Fintype.card k : ℂ) • 1 := by
  letI : Representation.IsIrreducible rho := linearCharacterRepresentation_irreducible lam
  have ha : a ∈ b.support := hK (Finset.mem_insert_self a ∅)
  have hcusp : Cuspidal C ∅ rho := by
    intro J hJ
    exact (Finset.not_ssubset_empty J hJ).elim
  have hu := CarterPrincipalRankOneDegreesR19.unequal_degrees
    C hBN hproduct hroot pin hgeo hG1 a hK lam longest htwo hpair hkill
  have hnH := CarterWallLeviMembershipR16.representative_wall_mem_levi
    C hBN hroot pin hproduct (standardGeometry C hgeo) longest
      ∅ (Finset.empty_subset _) a ha
  obtain ⟨chi, psi, hlt, hchar, c, hc, _, hquad⟩ :=
    CarterLocalPositiveQuadraticR16.exists_positive_rescaling
      C hBN hproduct hroot hgeo pin longest htwo ∅ a hK ha (Finset.notMem_empty a)
      rho hcusp hpair hu hnH S hS
  have hf : rankOneCharacter C hgeo b ∅ a hK rho = fun g => chi g + psi g :=
    (CarterLocalCoefficientR16.character C hgeo ∅ a hK rho).symm.trans hchar
  obtain ⟨hchi, hpsi⟩ := ordered_degrees C hBN hproduct hroot pin hgeo hG1
    a hK lam hkill chi psi hlt hf
  refine ⟨hnH, c, hc, ?_⟩
  simpa only [hchi, hpsi, Nat.cast_one, div_one] using hquad

include hproduct pin hG1 htwo hkill in
theorem exists_ambient_q :
    ∃ c : ℂ, c ≠ 0 ∧
      (c • (CarterLocalQuadraticTransferR16.ambient C hgeo ∅ a hK rho
        hBN hroot w hpair S hS).toLinearMap) ^ 2 =
      ((Fintype.card k : ℂ) - 1) •
        (c • (CarterLocalQuadraticTransferR16.ambient C hgeo ∅ a hK rho
          hBN hroot w hpair S hS).toLinearMap) + (Fintype.card k : ℂ) • 1 := by
  obtain ⟨hnH, c, hc, hquad⟩ :=
    exists_local_q C hBN hproduct hroot pin hgeo hG1 a hK lam hkill longest htwo hpair S hS
  refine ⟨c, hc, ?_⟩
  have h := CarterLocalQuadraticTransferR16.quadratic_transfer
    C hgeo ∅ a hK rho hBN hroot w hpair hnH S hS c (Fintype.card k : ℂ)
      (by simpa only [pow_two] using hquad)
  simpa only [pow_two] using h

end Feit.CarterPrincipalRankOneParameterR19
