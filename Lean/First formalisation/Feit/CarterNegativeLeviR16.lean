import Feit.CarterNegativeBaseR16
import Feit.CarterLeviSylowR16
import Feit.CarterOriginalAllBaseGeometryR15

/-! The negative radical is the actual radical for the constructed opposite
base. Its Levi is the same original Levi, and its join with the negative Levi
root subgroup is the actual opposite Sylow subgroup. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.CarterNegativeLeviR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterNegativeBaseR16 CarterMovingRootGroupsR15 CarterPositiveLeviUR15
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def negativeLeviU (J : Finset I) : Subgroup G :=
  C.generatedRoots {a | ¬b.IsPos a ∧ a ∈ C.rootsIn J}

def negativeRadical (J : Finset I) : Subgroup G :=
  C.generatedRoots {a | ¬b.IsPos a ∧ a ∉ C.rootsIn J}

theorem rootsIn_negativeSet (J : Finset I) :
    C.rootsIn (negativeSet P J) = C.rootsIn J := by
  change {a | P.root a ∈ C.rootSpan (negativeSet P J)} = _
  rw [rootSpan_negativeSet]
  rfl

theorem levi_negativeSet (J : Finset I) :
    C.levi (negativeSet P J) = C.levi J := by
  change D.T ⊔ C.generatedRoots (C.rootsIn (negativeSet P J)) = _
  rw [rootsIn_negativeSet]
  rfl

theorem radical_negativeBase (J : Finset I) :
    C.radical (negativeBase P b) (negativeSet P J) = negativeRadical C J := by
  unfold RootCoordinates.radical negativeRadical
  rw [rootsIn_negativeSet]
  simp only [negativeBase_isPos]

theorem negativeLeviU_le_levi (J : Finset I) :
    negativeLeviU C J ≤ C.levi J := by
  apply le_trans _ (show C.generatedRoots (C.rootsIn J) ≤ C.levi J from le_sup_right)
  exact iSup_le fun a => iSup_le fun ha =>
    le_iSup_of_le a (le_iSup_of_le ha.2 le_rfl)

theorem longest_pos_iff (a : I) :
    b.IsPos (C.act C.longest a) ↔ ¬b.IsPos a := by
  constructor
  · intro hp ha
    exact CarterGlobalLongestR15.longest_reverses C a ha hp
  · intro ha
    have hp := (reflected_self_pos_iff P b a).mpr ha
    have hn := CarterGlobalLongestR15.longest_reverses C (P.reflectionPerm a a) hp
    change ¬b.IsPos (rootAction P C.rootWeyl C.longest (P.reflectionPerm a a)) at hn
    rw [rootAction_reflected_self] at hn
    by_contra h
    exact hn ((reflected_self_pos_iff P b _).mpr h)

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)

include hBN hproduct hroot in
theorem negativeU_eq_generated :
    C.negativeU = C.generatedRoots {a | ¬b.IsPos a} := by
  have hinv : C.longest⁻¹ = C.longest := inv_eq_of_mul_eq_one_left
    (by simpa only [pow_two] using CarterGlobalLongestR15.longest_square C)
  have hl := CarterLiftAveragesR15.conjugate_lift C D.U
    (torus_le_normalizer_U C hBN) (C.lift C.longest)⁻¹ C.longest
    (by rw [map_inv, C.lift_quotient, hinv])
  change C.conjugate (C.representative C.longest)⁻¹ D.U = _
  change C.conjugate (C.representative C.longest)⁻¹ D.U =
    C.conjugate (C.representative C.longest) D.U at hl
  rw [hl, CarterInversionGeneratedR15.U_eq_generated_positive C hBN hproduct,
    generatedRoots_conjugate C hBN hroot]
  congr 1
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact CarterGlobalLongestR15.longest_reverses C z hz
  · intro ha
    refine ⟨(C.act C.longest).symm a, ?_, (C.act C.longest).apply_symm_apply a⟩
    by_contra hn
    have hp := (longest_pos_iff C ((C.act C.longest).symm a)).mpr hn
    exact ha (by simpa only [Equiv.apply_symm_apply] using hp)

include hBN hproduct hroot in
theorem negativeLeviU_sup_radical (J : Finset I) :
    negativeLeviU C J ⊔ negativeRadical C J = C.negativeU := by
  rw [negativeU_eq_generated C hBN hproduct hroot]
  apply le_antisymm
  · apply sup_le
    · exact iSup_le fun a => iSup_le fun ha =>
        le_iSup_of_le a (le_iSup_of_le ha.1 le_rfl)
    · exact iSup_le fun a => iSup_le fun ha =>
        le_iSup_of_le a (le_iSup_of_le ha.1 le_rfl)
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    by_cases h : a ∈ C.rootsIn J
    · have hh : C.rootGroup a ≤ negativeLeviU C J :=
        le_iSup_of_le a (le_iSup_of_le (show a ∈ {a | ¬b.IsPos a ∧ a ∈ C.rootsIn J}
          from ⟨ha, h⟩) le_rfl)
      exact hh.trans le_sup_left
    · have hh : C.rootGroup a ≤ negativeRadical C J :=
        le_iSup_of_le a (le_iSup_of_le (show a ∈ {a | ¬b.IsPos a ∧ a ∉ C.rootsIn J}
          from ⟨ha, h⟩) le_rfl)
      exact hh.trans le_sup_right

include hBN hroot in
theorem negative_split (hgeo : StandardLeviSplits C) (J : Finset I)
    (hJ : J ⊆ b.support) : LeviSplit (C.levi J) (negativeRadical C J) := by
  have hneg : negativeSet P J ⊆ (negativeBase P b).support := by
    rw [negativeBase_support]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_map.mpr ⟨z, hJ hz, rfl⟩
  have hs := (CarterOriginalAllBaseGeometryR15.geometry_of_standard_splits
    C hBN hroot hgeo).full (negativeBase P b) (negativeSet P J) hneg
  rwa [levi_negativeSet, radical_negativeBase] at hs

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

def negativeSylow : Sylow p G :=
  (MulAut.conj (C.representative C.longest)⁻¹) •
    CarterGlobalPCoreR16.unipotentSylow C pin hproduct hBN

theorem negativeSylow_coe :
    (negativeSylow C hBN hproduct pin : Subgroup G) = C.negativeU := rfl

end Feit.CarterNegativeLeviR16
