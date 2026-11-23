import Feit.CarterWallLeviMembershipR16
import Feit.CarterOriginalAllBaseGeometryR15
import Feit.CarterAllBaseLongestConjugationR15
import Feit.CarterRepresentativeCharacterR15
import Feit.CarterOffGammaRawReverseR15

/-! Membership of the literal chosen wall lift for an arbitrary admissible
base. Actual base transport moves the standard proof, and the original torus
kernel removes the chosen representative's conjugation defect. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleWallLeviR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 CarterMovingParabolicR15 CarterTransportedBaseR15
open CarterAllBaseLeviGeometryR15 CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem conjugate_representative_mem_levi (w v : D.W) (J : Finset I)
    (hv : C.representative v ∈ C.levi J) :
    C.representative (w * v * w⁻¹) ∈ C.levi (C.imageSimple w J) := by
  have hm : C.representative w * C.representative v * (C.representative w)⁻¹ ∈
      C.levi (C.imageSimple w J) := by
    rw [← levi_conjugate C hBN hroot]
    exact Subgroup.mem_map.mpr ⟨C.representative v, hv, rfl⟩
  obtain ⟨t, ht⟩ := CarterRepresentativeCharacterR15.exists_conjugate_torus_factor C w v
  have htmem : (t : G) ∈ C.levi (C.imageSimple w J) :=
    CarterRepresentativeDefectR15.torus_le_levi C _ t.property
  have h := (C.levi (C.imageSimple w J)).mul_mem hm
    ((C.levi (C.imageSimple w J)).inv_mem htmem)
  rw [ht, mul_inv_cancel_right] at h
  exact h

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)

include hBN hroot pin hproduct hgeo in
theorem representative_wall_mem_levi (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I)
    (hJa : insert a J ⊆ base.support) :
    C.representative (wall C longest base J a) ∈ C.levi (insert a J) := by
  obtain ⟨w, hbase⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  subst base
  let J0 := C.imageSimple w⁻¹ J
  let a0 := C.act w⁻¹ a
  have hforward : C.imageSimple w J0 = J := image_inverse C w J
  have ha0forward : C.act w a0 = a := by simp [a0, RootCoordinates.act]
  have hJa0 : insert a0 J0 ⊆ b.support := by
    have h := inverse_subset C (movedBase C w b) w rfl (insert a J) hJa
    simpa only [imageSimple_insert] using h
  have hm : C.representative (wall C longest b J0 a0) ∈ C.levi (insert a0 J0) :=
    CarterWallLeviMembershipR16.representative_wall_mem_levi
      C hBN hroot pin hproduct hgeo (standardLongest C longest)
      J0 ((Finset.subset_insert a0 J0).trans hJa0) a0
      (hJa0 (Finset.mem_insert_self a0 J0))
  have h := conjugate_representative_mem_levi C hBN hroot w
    (wall C longest b J0 a0) (insert a0 J0) hm
  have hwall := CarterAllBaseLongestConjugationR15.wall_conjugate
    C longest b w J0 a0 hJa0
  rw [hforward, ha0forward] at hwall
  rw [← hwall, imageSimple_insert, hforward, ha0forward] at h
  exact h

end Feit.CarterAdmissibleWallLeviR16
