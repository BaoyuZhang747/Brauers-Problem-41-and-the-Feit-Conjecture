import Feit.AlgebraicHomogeneousQuotientStatementR8

/-! Factor an actual group-scheme morphism through an actual closed subgroup
using its scheme kernel ideal. The group laws follow by cancellation of the
closed inclusion. No supplied subgroup factorization or pointwise test is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClosedGroupSchemeFactorR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))}
  (j : J ⟶ G) (f : H ⟶ G) (hj : IsClosedImmersion j.hom.hom.left)
  (hk : j.hom.hom.left.ker ≤ f.hom.hom.left.ker)

def overLift : H.X ⟶ J.X := by
  letI := hj
  refine Over.homMk (IsClosedImmersion.lift j.hom.hom.left f.hom.hom.left hk) ?_
  rw [←j.hom.hom.w,←Category.assoc,IsClosedImmersion.lift_fac]
  exact f.hom.hom.w

theorem overLift_fac : overLift k j f hj hk ≫ j.hom.hom=f.hom.hom := by
  letI := hj
  apply Over.OverMorphism.ext
  exact IsClosedImmersion.lift_fac _ _ _

instance overLift_isMonHom : IsMonHom (overLift k j f hj hk) := by
  letI := hj
  letI : Mono j.hom.hom := Over.mono_of_mono_left j.hom.hom
  constructor
  · apply (cancel_mono j.hom.hom).mp
    rw [Category.assoc,overLift_fac,IsMonHom.one_hom,IsMonHom.one_hom]
  · apply (cancel_mono j.hom.hom).mp
    rw [Category.assoc,overLift_fac,IsMonHom.mul_hom,
      Category.assoc,IsMonHom.mul_hom,←Category.assoc,tensorHom_comp_tensorHom,
      overLift_fac]

def lift : H ⟶ J := Grp.homMk (overLift k j f hj hk)

theorem lift_fac : lift k j f hj hk ≫ j=f := by
  apply Grp.hom_ext
  exact overLift_fac k j f hj hk

end Feit.ClosedGroupSchemeFactorR8
