import Feit.CarterStableWallOutsideParabolicR16
import Feit.CarterOriginalAllBaseGeometryR15
import Feit.CarterMovingWallConditionsR15
import Feit.CarterAllBaseLongestConjugationR15
import Feit.CarterOffGammaRawReverseR15

/-! Off-identity support at an arbitrary actual base. The original chosen
representative is transported with its genuine torus defect; no multiplicative
section or new local BN-pair is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleOutsideParabolicR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterMovingParabolicR15 CarterAllBaseLeviGeometryR15
open CarterMovingWallConditionsR15 CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct hroot hgeo pin in
theorem eq_one_of_stable_lift_mem (base : P.Base) (J : Finset I)
    (hJ : J ⊆ base.support) (w : D.W) (hstable : C.imageSimple w J = J)
    (hn : C.representative w ∈ C.parabolic base J) : w = 1 := by
  obtain ⟨v, he⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  subst base
  let J0 := C.imageSimple v⁻¹ J
  let w0 := v⁻¹ * w * v
  have hforward : C.imageSimple v J0 = J := image_inverse C v J
  have hconj : v * w0 * v⁻¹ = w := by simp [w0, mul_assoc]
  have hJ0 : J0 ⊆ b.support := inverse_subset C (movedBase C v b) v rfl J hJ
  have hstable0 : C.imageSimple w0 J0 = J0 := by
    apply (CarterMovingPairStabilizerR15.imageSimple_conjugate_iff
      C v w0 J0 J hforward).mp
    rw [hconj]
    exact hstable
  obtain ⟨t, ht⟩ := CarterRepresentativeCharacterR15.exists_conjugate_torus_factor C v w0
  have hc : C.representative v * C.representative w0 * (C.representative v)⁻¹ ∈
      C.parabolic (movedBase C v b) J := by
    rw [ht, hconj]
    exact (C.parabolic (movedBase C v b) J).mul_mem hn
      ((show C.levi J ≤ C.parabolic (movedBase C v b) J from le_sup_left)
        (CarterRepresentativeDefectR15.torus_le_levi C J t.property))
  have hP : C.conjugate (C.representative v) (C.parabolic b J0) =
      C.parabolic (movedBase C v b) J := by
    rw [parabolic_conjugate C hBN hroot, hforward]
  have hm : C.representative w0 ∈ C.parabolic b J0 := by
    rw [← hP] at hc
    obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp hc
    have hxe' : (MulAut.conj (C.representative v)) x =
        (MulAut.conj (C.representative v)) (C.representative w0) := hxe
    exact (MulAut.conj (C.representative v)).injective hxe' ▸ hx
  have hw0 := CarterStableWallOutsideParabolicR16.eq_one_of_stable_lift_mem
    C hBN hproduct hroot hgeo pin J0 hJ0 w0 hstable0 hm
  rw [hw0, mul_one, mul_inv_cancel] at hconj
  exact hconj.symm

theorem wall_ne_one (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I)
    (hJa : insert a J ⊆ base.support) (haJ : a ∉ J) :
    wall C longest base J a ≠ 1 := by
  obtain ⟨v, he⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  subst base
  let J0 := C.imageSimple v⁻¹ J
  let a0 := C.act v⁻¹ a
  have hforward : C.imageSimple v J0 = J := image_inverse C v J
  have ha0forward : C.act v a0 = a := by simp [a0, RootCoordinates.act]
  have hJa0 : insert a0 J0 ⊆ b.support := by
    have h := inverse_subset C (movedBase C v b) v rfl (insert a J) hJa
    simpa only [imageSimple_insert] using h
  have ha0J : a0 ∉ J0 := by
    intro h
    have hm := (act_mem_imageSimple_iff C v J0 a0).mpr h
    rw [hforward, ha0forward] at hm
    exact haJ hm
  have hw := CarterAllBaseLongestConjugationR15.wall_conjugate
    C longest b v J0 a0 hJa0
  rw [hforward, ha0forward] at hw
  intro h1
  have h0 : wall C longest b J0 a0 = 1 := by
    apply (MulAut.conj v).injective
    simpa only [map_one, MulAut.conj_apply] using hw.symm.trans h1
  exact CarterStableWallOutsideParabolicR16.standardWall_ne_one
    C (standardLongest C longest) J0 ((Finset.subset_insert a0 J0).trans hJa0)
    a0 (hJa0 (Finset.mem_insert_self a0 J0)) ha0J h0

end Feit.CarterAdmissibleOutsideParabolicR16
