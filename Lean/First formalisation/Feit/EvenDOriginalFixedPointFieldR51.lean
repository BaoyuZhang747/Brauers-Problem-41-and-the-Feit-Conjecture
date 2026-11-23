import Feit.GroupSchemePointEndPowerR11
import Feit.EndomorphismFixedPeriodR11

/-! The selected positive scheme root acts on the SAME rational group G^F.
Its inverse exists only after restriction to the fixed points of its positive
iterate. No inverse scheme Frobenius or equality from finite-point density is
used. The original selected scheme-word theorem supplies hbase in Case 1. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalFixedPointFieldR51
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11

theorem original_fixed_point_field
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    (sigma F : End G) (r : ℕ) (hr : 0 < r) (hbase : sigma ^ r = F) :
    ∃ phi : MulAut (fixedPoints k F),
      phi ^ r = 1 ∧
      (∀ s : fixedPoints k F,
        inclusion k F (phi s) = pointEnd k sigma (inclusion k F s)) ∧
      Function.Injective (inclusion k F) ∧
      (∀ s : fixedPoints k F,
        pointEnd k F (inclusion k F s) = inclusion k F s) := by
  let X := EndomorphismFixedPeriodR11.fixed (pointEnd k sigma) r
  have hX : X = fixedPoints k F := by
    ext x
    change ((pointEnd k sigma)^[r] x = x) ↔ (pointEnd k F x = x)
    rw [iterate_apply, hbase]
    rfl
  let e : X ≃* fixedPoints k F := MulEquiv.subgroupCongr hX
  let a := EndomorphismFixedPeriodR11.automorphism (pointEnd k sigma) r hr
  let phi : MulAut (fixedPoints k F) := e.symm.trans (a.trans e)
  have hval (s : fixedPoints k F) :
      inclusion k F (phi s) = pointEnd k sigma (inclusion k F s) := by
    rfl
  have hpow (n : ℕ) (s : fixedPoints k F) :
      inclusion k F ((phi ^ n) s) = (pointEnd k sigma)^[n] (inclusion k F s) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change inclusion k F (phi ((phi ^ n) s)) = _
      rw [hval, ih, Function.iterate_succ_apply']
  refine ⟨phi, ?_, hval, Subtype.val_injective, ?_⟩
  · apply MulEquiv.ext
    intro s
    apply Subtype.ext
    have hs := hpow r s
    rw [iterate_apply, hbase] at hs
    exact hs.trans s.property
  · intro s
    exact s.property

end Feit.EvenDOriginalFixedPointFieldR51
