import Feit.EvenDOriginalActorIndicesR46
import Feit.EvenDTrialityCommonFibreR43

/-! The original full pair stabilizer maps onto the whole outer actor because
it contains both constructed branches of indices three and two. The normal
supplement and the two common-fibre indices are then deductions. This is the
specific source sentence following H intersection S equals M; it does not
assume a complement in H or assume the desired full-actor supplement. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalFullSupplementR46
open VirtualDiagonalCentralizer EvenDTrialityCommonFibreR43

variable {A : Type} [Group A] (N H L2 L3 : Subgroup A) [N.Normal]
  (Actor2 Actor3 : Subgroup (A ⧸ N))
  (hL2 : L2 ≤ H) (hL3 : L3 ≤ H)
  (himage2 : L2.map (quotientProjection N)=Actor2)
  (himage3 : L3.map (quotientProjection N)=Actor3)
  (hindex2 : Actor2.index=3) (hindex3 : Actor3.index=2)

include hL2 hL3 himage2 himage3 hindex2 hindex3 in
/-- The actual H image contains two subgroups with coprime indices. -/
theorem original_full_image : H.map (quotientProjection N)=⊤ := by
  have h2 : Actor2 ≤ H.map (quotientProjection N) := by
    rw [← himage2]
    exact Subgroup.map_mono hL2
  have h3 : Actor3 ≤ H.map (quotientProjection N) := by
    rw [← himage3]
    exact Subgroup.map_mono hL3
  have hd2 := Subgroup.index_dvd_of_le h2
  have hd3 := Subgroup.index_dvd_of_le h3
  rw [hindex2] at hd2
  rw [hindex3] at hd3
  have hd := Nat.dvd_gcd hd2 hd3
  have hone : (H.map (quotientProjection N)).index=1 := by
    simpa using hd
  exact Subgroup.index_eq_one.mp hone

include hL2 hL3 himage2 himage3 hindex2 hindex3 in
/-- The full original stabilizer supplement follows from the same two
constructed branches, without a splitting assumption. -/
theorem original_full_supplement : N ⊔ H=⊤ := by
  have himage := original_full_image N H L2 L3 Actor2 Actor3
    hL2 hL3 himage2 himage3 hindex2 hindex3
  have hker : (quotientProjection N).ker=N := QuotientGroup.ker_mk' N
  have heq := Subgroup.comap_map_eq (quotientProjection N) H
  rw [himage,Subgroup.comap_top,hker] at heq
  simpa only [sup_comm] using heq.symm

variable [Finite A]

include hL2 hL3 himage2 himage3 hindex2 hindex3 in
/-- These are the indices of the actual common-fibre preimages D2 and D3,
not merely indices of abstract or independently chosen actors. -/
theorem original_common_fibre_indices :
    (preimageActor N H Actor2).index=3 ∧
      (preimageActor N H Actor3).index=2 := by
  have hcover := original_full_supplement N H L2 L3 Actor2 Actor3
    hL2 hL3 himage2 himage3 hindex2 hindex3
  exact ⟨(preimageActor_index N H hcover Actor2).trans hindex2,
    (preimageActor_index N H hcover Actor3).trans hindex3⟩

end Feit.EvenDOriginalFullSupplementR46
