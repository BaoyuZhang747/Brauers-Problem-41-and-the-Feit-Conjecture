import Feit.MarkedLinearRetainedLiftR6
import Feit.MarkedLinearInflationPacketsR6
import Feit.RetainedLowerProjectionR6

/-! The actual retained linear lift preserves both determinant-one
intersections used in the original parabolic inflation packet. -/

noncomputable section
namespace Feit.MarkedLinearRetainedLowerR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6

variable (K : Type) [Field K] [Finite K] (l v : ℕ)

theorem lower_image :
    ((Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Index l v) K →*
      ambient K l v).range.subgroupOf (parabolic K l v)).map (leviProjection K l v)=
      MarkedLinearInflationPacketsR6.leviSpecial K l v := by
  change ((GeneralLinearDeterminantQuotientR3.specialImage K (Index l v)).subgroupOf
    (parabolic K l v)).map (leviProjection K l v)=_
  rw [← GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)]
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    change Matrix.GeneralLinearGroup.det (leviProjection K l v g).val=1
    rw [leviProjection_det]
    exact hg
  · intro hy
    obtain ⟨g,hg⟩ := MarkedLinearInflationPacketsR6.specialProjection_surjective K l v ⟨y,hy⟩
    exact ⟨g.val,g.property,congrArg Subtype.val hg⟩

variable (b : BKNT.subgroupAutomorphisms (specialParabolic K l v))
  (E : MulAut (ambient K l v))
  (hE : ∀ x, E (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))
  (EP : MulAut (parabolic K l v)) (hEP : ∀ t, (EP t).val=E t.val)
  (EL : MulAut (levi K l v)) (hsquare : ∀ t, leviProjection K l v (EP t)=EL (leviProjection K l v t))

include hE hEP in
theorem lower_parabolic_mem_iff (t : parabolic K l v) :
    EP t ∈ MarkedLinearInflationPacketsR6.parabolicSpecial K l v ↔
      t ∈ MarkedLinearInflationPacketsR6.parabolicSpecial K l v := by
  change EP t ∈ Matrix.GeneralLinearGroup.det.ker.subgroupOf (parabolic K l v) ↔
    t ∈ Matrix.GeneralLinearGroup.det.ker.subgroupOf (parabolic K l v)
  rw [GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)]
  exact RetainedLowerProjectionR6.lower_parabolic_mem_iff Matrix.SpecialLinearGroup.toGL
    (specialParabolic K l v) b E hE (parabolic K l v) EP hEP t

include hE hEP hsquare in
theorem lower_levi_mem_iff (y : levi K l v) :
    EL y ∈ MarkedLinearInflationPacketsR6.leviSpecial K l v ↔
      y ∈ MarkedLinearInflationPacketsR6.leviSpecial K l v :=
  RetainedLowerProjectionR6.lower_levi_mem_iff Matrix.SpecialLinearGroup.toGL
    (specialParabolic K l v) b E hE (parabolic K l v) EP hEP (leviProjection K l v) EL hsquare
    (MarkedLinearInflationPacketsR6.leviSpecial K l v) (lower_image K l v) y

end Feit.MarkedLinearRetainedLowerR6
