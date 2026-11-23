import Feit.EvenDOriginalLeviKernelR45
import Feit.EvenDOriginalVirtualMatchedR44

/-! The original D4 kernel supplies the exact R41 quotient-skew inputs.
Normal coordinates are the literal embedded S; the lower group is the
literal M semidirect B. Its normal intersection lies in the actual field
kernel, where the constructed action is inner conjugation on the SAME
point. The centreless/true-complement hypotheses give the whole ambient
centralizer and hence the full scalar-kernel identity. No desired full
fiber action, normal-action dictionary or scalar identity is a premise. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalLeviKernelIdentitiesR45
open AlgebraicSchemeActionR8 GroupSchemeImageNormalizerR8
open EvenDOriginalLeviKernelR45 E6O8OriginalKernelCoordinatesR44
open HomogeneousSkewFiberSchemeIdentitiesR8

variable {S B : Type} [Group S] [Group B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (Gamma : Subgroup B) [Gamma.Normal]
  (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
  (e : S →* (base k ⟶ G.X)) (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S), e s ≫ (graph g).hom.hom.hom=e (a g.val s))

local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "K0" => kernel a Gamma L
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint

def normalPoints : N →* (base k ⟶ G.X) :=
  e.comp (EvenDOriginalAmbientFibreR44.normalEquiv a).symm.toMonoidHom

private theorem conjugate_left (x : S ⋊[a] B) (s : S) :
    (x * SemidirectProduct.inl s * x⁻¹).left=x.left*a x.right s*x.left⁻¹ := by
  have h : a x.right (a x.right⁻¹ x.left⁻¹)=x.left⁻¹ := by
    rw [map_inv a x.right]
    exact (a x.right).apply_symm_apply _
  simp only [SemidirectProduct.mul_left,SemidirectProduct.mul_right,
    SemidirectProduct.left_inl,SemidirectProduct.right_inl,
    SemidirectProduct.inv_left,mul_one,h]

theorem original_normal_covariance (z : K0) (n : N) :
    normalPoints a k G e n ≫ (Kact z).hom.hom.hom=
      normalPoints a k G e (SkewLeviFiberProduct.action N L z.val n) := by
  obtain ⟨s,rfl⟩ := (EvenDOriginalAmbientFibreR44.normalEquiv a).surjective n
  change e s ≫ (Kact z).hom.hom.hom=
    e ((z.val.val*SemidirectProduct.inl s*z.val.val⁻¹).left)
  rw [conjugate_left]
  exact original_point_covariance a M b hab Gamma k G e graph hpoint z s

theorem normal_intersection_le_kernel : (N).subgroupOf L ≤ K0 := by
  intro z hz
  change QuotientGroup.mk' Gamma z.val.right=1
  have hr : z.val.right=1 := hz
  rw [hr,map_one]

/-- The exact inner-scheme identity required by R41, on the original
intersection, with the actual normal inclusion rather than a new copy. -/
theorem original_intersection_inner (m : (N ⊓ L : Subgroup (S ⋊[a] B))) :
    (Kact (intersectionIntoH N L K0
      (normal_intersection_le_kernel a M b hab Gamma) m)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate k G
        (normalPoints a k G e (intersectionToN N L m))
        (normalPoints a k G e (intersectionToN N L m)) := by
  let z : K0 := intersectionIntoH N L K0
    (normal_intersection_le_kernel a M b hab Gamma) m
  have hr : z.val.val.right=1 := m.property.1
  have hg : (⟨z.val.val.right,right_mem a Gamma L z⟩ : Gamma)=1 := Subtype.ext hr
  have hk := E6ProperLeviO8KernelActionR43.kernelAction_apply a Gamma
    (coordinates a Gamma L) (right_mem a Gamma L) k G (innerAction k G e) graph
    (graph_inner_compatibility a Gamma k G e graph hpoint) z
  change Kact z=innerAction k G e z.val.val.left * graph ⟨z.val.val.right,_⟩ at hk
  rw [hg,map_one,mul_one] at hk
  change (Kact z).hom.hom.hom=_
  rw [hk]
  exact inner_translation k G (e m.val.left)

variable (hcentre : Subgroup.center S=⊥)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)

include hcentre houter in
theorem centralizer_le_kernel :
    (VirtualDiagonalCentralizer.centralizer N).subgroupOf L ≤ K0 := by
  intro z hz
  have hz0 : z.val=1 := by
    have hm : z.val ∈ VirtualDiagonalCentralizer.centralizer N := hz
    rw [EvenDOriginalVirtualMatchedR44.centralizer_eq_bot a hcentre houter] at hm
    exact Subgroup.mem_bot.mp hm
  have hz1 : z=1 := Subtype.ext hz0
  rw [hz1]
  exact (K0).one_mem

include hcentre houter in
theorem original_whole_centralizer_identity
    (m : (VirtualDiagonalCentralizer.centralizer N ⊓ L : Subgroup (S ⋊[a] B))) :
    Kact (intersectionIntoH (VirtualDiagonalCentralizer.centralizer N) L K0
      (centralizer_le_kernel a M b hab Gamma hcentre houter) m)=1 := by
  have hm : m=1 := by
    apply Subtype.ext
    exact Subgroup.mem_bot.mp
      ((EvenDOriginalVirtualMatchedR44.centralizer_eq_bot a hcentre houter).le m.property.1)
  rw [hm,map_one,map_one]

end Feit.EvenDOriginalLeviKernelIdentitiesR45
