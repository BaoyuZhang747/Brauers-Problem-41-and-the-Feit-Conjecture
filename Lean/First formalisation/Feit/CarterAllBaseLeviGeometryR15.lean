import Feit.CarterLeviSplitMapR15
import Feit.CarterMovingParabolicR15
import Feit.CarterLongestConjugationR15

/-! Construct all-base Levi geometry from the original-base splits and an
actual Weyl transport of each base. The transport premise is an internal
geometric obligation, not an additional published input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAllBaseLeviGeometryR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterMovingParabolicR15 CarterMovingRootGroupsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem inverse_subset (base : P.Base) (w : D.W)
    (he : movedBase C w b = base) (J : Finset I) (hJ : J ⊆ base.support) :
    C.imageSimple w⁻¹ J ⊆ b.support := by
  intro a ha
  obtain ⟨i, hi, hia⟩ := Finset.mem_map.mp ha
  have hb : i ∈ (movedBase C w b).support := by rw [he]; exact hJ hi
  rw [movedBase_support] at hb
  obtain ⟨k, hk, hki⟩ := Finset.mem_map.mp hb
  change C.act w k = i at hki
  change C.act w⁻¹ i = a at hia
  have hc : C.act w⁻¹ (C.act w k) = k := by simp [RootCoordinates.act]
  rw [← hki, hc] at hia
  exact hia ▸ hk

theorem image_inverse (w : D.W) (J : Finset I) :
    C.imageSimple w (C.imageSimple w⁻¹ J) = J := by
  simpa only [inv_inv] using CarterLongestConjugationR15.imageSimple_inv C w⁻¹ J

theorem geometry {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
    (hbase : ∀ base : P.Base, ∃ w : D.W, movedBase C w b = base) :
    LeviGeometry C := by
  constructor
  · intro base J hJ
    obtain ⟨w, he⟩ := hbase base
    have hs := hgeo.full (C.imageSimple w⁻¹ J) (inverse_subset C base w he J hJ)
    have hm := CarterLeviSplitMapR15.map (MulAut.conj (C.representative w)).toMonoidHom
      (MulAut.conj (C.representative w)).injective hs
    change LeviSplit (C.conjugate (C.representative w) (C.levi (C.imageSimple w⁻¹ J)))
      (C.conjugate (C.representative w) (C.radical b (C.imageSimple w⁻¹ J))) at hm
    rw [levi_conjugate C hBN hroot, radical_conjugate C hBN hroot,
      image_inverse, he] at hm
    exact hm
  · intro base J K hJK hK
    obtain ⟨w, he⟩ := hbase base
    have hsub : C.imageSimple w⁻¹ J ⊆ C.imageSimple w⁻¹ K :=
      Finset.map_subset_map.mpr hJK
    have hs := hgeo.local_split _ _ hsub (inverse_subset C base w he K hK)
    have hm := CarterLeviSplitMapR15.map (MulAut.conj (C.representative w)).toMonoidHom
      (MulAut.conj (C.representative w)).injective hs
    change LeviSplit (C.conjugate (C.representative w) (C.levi (C.imageSimple w⁻¹ J)))
      (C.conjugate (C.representative w)
        (localRadical C b (C.imageSimple w⁻¹ J) (C.imageSimple w⁻¹ K))) at hm
    rw [levi_conjugate C hBN hroot, localRadical_conjugate C hBN hroot,
      image_inverse, image_inverse, he] at hm
    exact hm
  · intro base J K hJK hK
    obtain ⟨w, he⟩ := hbase base
    have hsub : C.imageSimple w⁻¹ J ⊆ C.imageSimple w⁻¹ K :=
      Finset.map_subset_map.mpr hJK
    have hs := hgeo.local_le _ _ hsub (inverse_subset C base w he K hK)
    have hm := Subgroup.map_mono (f := (MulAut.conj (C.representative w)).toMonoidHom) hs
    change C.conjugate (C.representative w)
      (localParabolic C b (C.imageSimple w⁻¹ J) (C.imageSimple w⁻¹ K)) ≤
      C.conjugate (C.representative w) (C.levi (C.imageSimple w⁻¹ K)) at hm
    rw [localParabolic_conjugate C hBN hroot, levi_conjugate C hBN hroot,
      image_inverse, image_inverse, he] at hm
    exact hm

end Feit.CarterAllBaseLeviGeometryR15
