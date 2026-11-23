import Feit.CarterLocalRadicalRootsR15
import Feit.CarterPositiveSubsystemTransportR15
import Feit.CarterTransportedIrreducibleR15
import Feit.CarterLongestConjugationR15

/-! The original local radical and cuspidality move under the SAME arbitrary
normalizer lift. Root positivity is only used inside the original Levi span;
neither a radical covariance nor transported cuspidality is an input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterTransportedCuspidalR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLocalRootNormalizationR15 CarterLocalRadicalRootsR15
open CarterMovingRootGroupsR15 CarterMovingRootSpanR14 CarterLiftAveragesR15
open CarterArbitraryMovingThetaR15 CarterPositiveSubsystemTransportR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem localRootU_conjugate_lift {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (M J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) :
    C.conjugate (a : G) (localRootU C M J) =
      localRootU C (C.imageSimple w M) K := by
  have hnorm : D.T ≤ Subgroup.normalizer (localRootU C M J) := by
    intro t ht
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    exact torus_conjugate_generatedRoots C hBN ⟨t, ht⟩
      {i | b.IsPos i ∧ i ∈ C.rootsIn J ∧ i ∉ C.rootsIn M}
  rw [conjugate_lift C (localRootU C M J) hnorm a w ha]
  unfold localRootU
  rw [generatedRoots_conjugate C hBN hroot]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(isPos_act_iff_of_mem_rootsIn C J K hJ hK w hw x hx.2.1).mpr hx.1,
      ?_, ?_⟩
    · rw [← hw]
      exact (rootsIn_act_iff C J w x).mpr hx.2.1
    · exact fun hm => hx.2.2 ((rootsIn_act_iff C M w x).mp hm)
  · intro hz
    let x := (C.act w).symm z
    have he : C.act w x = z := (C.act w).apply_symm_apply z
    have hxJ : x ∈ C.rootsIn J := by
      apply (rootsIn_act_iff C J w x).mp
      rw [hw, he]
      exact hz.2.1
    have hxpos : b.IsPos x := by
      apply (isPos_act_iff_of_mem_rootsIn C J K hJ hK w hw x hxJ).mp
      rw [he]
      exact hz.1
    have hxM : x ∉ C.rootsIn M := by
      intro hm
      apply hz.2.2
      have hh := (rootsIn_act_iff C M w x).mpr hm
      rwa [he] at hh
    exact ⟨x, ⟨hxpos, hxJ, hxM⟩, he⟩

theorem localRadical_conjugate_lift {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
    (hcomm : OrderedCommutators C) (hgeo : StandardLeviSplits C)
    (M J K : Finset I) (hMJ : M ⊆ J)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) :
    C.conjugate (a : G) (C.radical b M ⊓ C.levi J) =
      C.radical b (C.imageSimple w M) ⊓ C.levi K := by
  have hMK : C.imageSimple w M ⊆ K := by
    rw [← hw]
    exact Finset.map_subset_map.mpr hMJ
  rw [← localRootU_eq_radical_inf_levi C hBN hproduct hcomm hgeo M J hMJ hJ,
    ← localRootU_eq_radical_inf_levi C hBN hproduct hcomm hgeo
      (C.imageSimple w M) K hMK hK]
  exact localRootU_conjugate_lift C hBN hroot M J K hJ hK w hw a ha

theorem transportedRho_cuspidal {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
    (hcomm : OrderedCommutators C) (hgeo : StandardLeviSplits C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (hcusp : Cuspidal C J rho) :
    Cuspidal C K (transportedRho C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha) rho) := by
  intro N hN v hv
  let M := C.imageSimple w⁻¹ N
  have hback : C.imageSimple w⁻¹ K = J := by
    rw [← hw, CarterLongestConjugationR15.imageSimple_inv]
  have hM : M ⊂ J := by
    rw [← hback]
    exact Finset.map_ssubset_map.mpr hN
  have hMN : C.imageSimple w M = N := by
    simpa only [M, inv_inv] using CarterLongestConjugationR15.imageSimple_inv C w⁻¹ N
  apply hcusp M hM v
  intro u
  let z : G := MulAut.conj (a : G) (u.val : G)
  have hz : z ∈ C.radical b N ⊓ C.levi K := by
    have hh : z ∈ C.conjugate (a : G) (C.radical b M ⊓ C.levi J) :=
      Subgroup.mem_map.mpr ⟨(u.val : G), ⟨u.property, u.val.property⟩, rfl⟩
    rw [localRadical_conjugate_lift C hBN hroot hproduct hcomm hgeo
      M J K hM.le hJ hK w hw a ha, hMN] at hh
    exact hh
  let zK : C.levi K := ⟨z, hz.2⟩
  let zR : (C.radical b N).subgroupOf (C.levi K) := ⟨zK, hz.1⟩
  have hvz := hv zR
  change rho (conjugateLeviMap C J K (a : G)
    (inverse_levi_mem C hBN hroot J K w hw a ha) zK) v = v at hvz
  have he : conjugateLeviMap C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha) zK = u.val := by
    apply Subtype.ext
    change (a : G)⁻¹ * ((a : G) * (u.val : G) * (a : G)⁻¹) *
      ((a : G)⁻¹)⁻¹ = (u.val : G)
    group
  rwa [he] at hvz

end Feit.CarterTransportedCuspidalR15
