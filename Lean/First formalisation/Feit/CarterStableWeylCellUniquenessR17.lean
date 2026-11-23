import Feit.CarterDistinguishedDoubleCosetR17
import Feit.CarterPositiveSubsystemTransportR15
import Feit.CarterAdditiveGalleryR15

/-! Standard-subsystem elements preserving its simple roots are trivial.
Consequently a Weyl double coset contains at most one simple-set stabilizer.
The correspondence with actual group double cosets is a separate obligation. -/
noncomputable section
namespace Feit.CarterStableWeylCellUniquenessR17
open CarterSplitRootCarrierR14 CarterLongestConjugationR15
open CarterDistinguishedDoubleCosetR17 CarterAdditiveGalleryR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem eq_one_of_subsystem_of_stable (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ subsystem C J) (hs : C.imageSimple w J = J) : w = 1 := by
  apply CarterLongestUniquenessR15.eq_one_of_preserves_subsystem C J hJ w hw
  intro a ha hp
  exact CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
    C J J hJ hJ w hs a hp ha

theorem eq_of_same_doubleCoset_of_stable (J : Finset I) (hJ : J ⊆ b.support)
    (u v : D.W) (hu : C.imageSimple u J = J) (hv : C.imageSimple v J = J)
    (hcell : inDoubleCoset C J J u v) : v = u := by
  obtain ⟨a, ha, z, hz, he⟩ := hcell
  have hconj : u * z * u⁻¹ ∈ subsystem C J := by
    simpa only [hu] using conjugate_mem C u J z hz
  have hsub : v * u⁻¹ ∈ subsystem C J := by
    rw [he]
    simpa only [mul_assoc] using (subsystem C J).mul_mem ha hconj
  have hi : C.imageSimple u⁻¹ J = J := by
    simpa only [hu] using imageSimple_inv C u J
  have hs : C.imageSimple (v * u⁻¹) J = J := by
    rw [imageSimple_mul, hi, hv]
  exact mul_inv_eq_one.mp (eq_one_of_subsystem_of_stable C J hJ (v * u⁻¹) hsub hs)

end Feit.CarterStableWeylCellUniquenessR17
