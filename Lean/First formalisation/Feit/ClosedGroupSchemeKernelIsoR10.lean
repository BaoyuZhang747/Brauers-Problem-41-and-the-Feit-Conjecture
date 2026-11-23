import Feit.ClosedGroupSchemeFactorR8

/-! WORK ONLY. Two actual closed group-scheme inclusions with equal ideal
kernels present the same closed subgroup. The inverse maps are the two
closed-immersion lifts, with inverses proved by monomorphism cancellation.
This does not invert a Frobenius map or compare different Lang schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClosedGroupSchemeKernelIsoR10
open ClosedGroupSchemeFactorR8
universe u
variable (k : Type u) [Field k]
  {G H J : Grp (Over (Spec (CommRingCat.of k)))}
  (f : H ⟶ G) (j : J ⟶ G)
  (hf : IsClosedImmersion f.hom.hom.left)
  (hj : IsClosedImmersion j.hom.hom.left)
  (he : f.hom.hom.left.ker=j.hom.hom.left.ker)

private theorem lifts_inverse :
    lift k j f hj he.symm.le ≫ lift k f j hf he.le=𝟙 H := by
  letI := hf
  letI : Mono f.hom.hom := Over.mono_of_mono_left f.hom.hom
  apply Grp.hom_ext
  apply (cancel_mono f.hom.hom).mp
  change (overLift k j f hj he.symm.le ≫ overLift k f j hf he.le) ≫
      f.hom.hom=(𝟙 H.X) ≫ f.hom.hom
  rw [Category.assoc,overLift_fac,overLift_fac,Category.id_comp]

/-- The actual isomorphism of the two closed subgroup presentations. -/
def iso : H ≅ J where
  hom := lift k j f hj he.symm.le
  inv := lift k f j hf he.le
  hom_inv_id := lifts_inverse k f j hf hj he
  inv_hom_id := lifts_inverse k j f hj hf he.symm

theorem iso_hom_fac : (iso k f j hf hj he).hom ≫ j=f :=
  lift_fac k j f hj he.symm.le

theorem iso_inv_fac : (iso k f j hf hj he).inv ≫ f=j :=
  lift_fac k f j hf he.le

end Feit.ClosedGroupSchemeKernelIsoR10
