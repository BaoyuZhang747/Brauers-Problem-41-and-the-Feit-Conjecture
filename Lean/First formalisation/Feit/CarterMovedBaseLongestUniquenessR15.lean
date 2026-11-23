import Feit.CarterAllBaseLeviGeometryR15

/-! Uniqueness of a subsystem reverser at a transported actual base.
Pulling back both elements reduces to the proved original Coxeter uniqueness;
no arbitrary-base Coxeter system or longest-uniqueness input is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovedBaseLongestUniquenessR15
open CarterSplitRootCarrierR14 CarterTransportedBaseR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem reverser_unique (base : P.Base) (z : D.W) (hz : movedBase C z b = base)
    (J : Finset I) (hJ : J ⊆ base.support) (u v : D.W)
    (hu : u ∈ subsystem C J) (hv : v ∈ subsystem C J)
    (huRev : ∀ a ∈ C.rootsIn J, base.IsPos a → ¬ base.IsPos (C.act u a))
    (hvRev : ∀ a ∈ C.rootsIn J, base.IsPos a → ¬ base.IsPos (C.act v a)) :
    u = v := by
  let J0 := C.imageSimple z⁻¹ J
  have hJ0 : J0 ⊆ b.support := CarterAllBaseLeviGeometryR15.inverse_subset C base z hz J hJ
  have hi : C.imageSimple z J0 = J := CarterAllBaseLeviGeometryR15.image_inverse C z J
  have hmem (s : D.W) (hs : s ∈ subsystem C J) :
      z⁻¹ * s * z ∈ subsystem C J0 := by
    simpa only [inv_inv] using conjugate_mem C z⁻¹ J s hs
  have hrev (s : D.W)
      (hs : ∀ a ∈ C.rootsIn J, base.IsPos a → ¬ base.IsPos (C.act s a)) :
      ∀ a ∈ C.rootsIn J0, b.IsPos a → ¬ b.IsPos (C.act (z⁻¹ * s * z) a) := by
    intro a ha hp hb
    have hza : C.act z a ∈ C.rootsIn J := by
      rw [← hi]
      exact (CarterMovingRootSpanR14.rootsIn_act_iff C J0 z a).mpr ha
    have hpz : base.IsPos (C.act z a) := by
      rw [← hz]
      exact (movedBase_isPos C z b a).mpr hp
    have hn := hs _ hza hpz
    apply hn
    rw [← hz]
    have ht := (movedBase_isPos C z b (C.act (z⁻¹ * s * z) a)).mpr hb
    simpa [RootCoordinates.act] using ht
  have he : z⁻¹ * u * z = z⁻¹ * v * z :=
    CarterLongestUniquenessR15.reverser_unique C J0 hJ0 _ _
      (hmem u hu) (hmem v hv) (hrev u huRev) (hrev v hvRev)
  have hh := congrArg (fun s : D.W => z * s * z⁻¹) he
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right,
    mul_inv_cancel, mul_one] using hh

end Feit.CarterMovedBaseLongestUniquenessR15
