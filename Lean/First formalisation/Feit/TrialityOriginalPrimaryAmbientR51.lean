import Feit.EvenDOriginalLeviKernelR45
import Feit.SkewLeviFiberEquiv

/-! Original T3 coordinates: the ambient S semidirect cyclic field actor
acts on the rotated group scheme by inner(S) times eta. Its restriction
to the literal primary lower subgroup supplies the four point/scheme
equations used by CountedScheme. No splitting of that lower subgroup,
inverse Frobenius, or desired fibre action is assumed. The original
rotated fixed-point inclusion and eta's point square remain precise inputs.
Only generic retained inner/semidirect APIs are reused from the D4 files. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalPrimaryAmbientR51
open AlgebraicSchemeActionR8 GroupSchemeImageNormalizerR8 GroupSchemeInnerEndR12

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S B : Type} [Group S] [Group B]
  (a : B →* MulAut S) (e : S →* (base k ⟶ G.X))
  (actor : B →* Aut G)
  (hpoint : ∀ b s, e s ≫ (actor b).hom.hom.hom = e (a b s))

include hpoint in
theorem inner_compatibility (b : B) :
    ((innerHom k G).comp e).comp (a b).toMonoidHom =
      (MulAut.conj (actor b)).toMonoidHom.comp ((innerHom k G).comp e) :=
  EvenDOriginalLeviKernelR45.graph_inner_compatibility a (⊤ : Subgroup B)
    k G e (actor.comp (⊤ : Subgroup B).subtype) (fun g s => hpoint g.val s)
    ⟨b, Subgroup.mem_top b⟩

def ambientAction : (S ⋊[a] B) →* Aut G :=
  SemidirectProduct.lift ((innerHom k G).comp e) actor
    (inner_compatibility k G a e actor hpoint)

theorem ambientAction_apply (z : S ⋊[a] B) :
    ambientAction k G a e actor hpoint z = innerHom k G (e z.left) * actor z.right := rfl

theorem ambient_point (z : S ⋊[a] B) (s : S) :
    e s ≫ (ambientAction k G a e actor hpoint z).hom.hom.hom =
      e (z.left * a z.right s * z.left⁻¹) := by
  change e s ≫ ((actor z.right).hom.hom.hom ≫
    (innerHom k G (e z.left)).hom.hom.hom) = _
  rw [← Category.assoc, hpoint]
  change GroupSchemeFixedPointActionR8.pointEnd k
    (innerEnd k G (e z.left)) (e (a z.right s)) = _
  rw [innerEnd_point, map_mul, map_mul, map_inv]

theorem ambient_conjugation (z : S ⋊[a] B) (s : S) :
    e s ≫ (ambientAction k G a e actor hpoint z).hom.hom.hom =
      e ((z * SemidirectProduct.inl s * z⁻¹).left) := by
  have hi : a z.right (a z.right⁻¹ z.left⁻¹) = z.left⁻¹ := by
    rw [map_inv a z.right]
    exact (a z.right).apply_symm_apply _
  simpa only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    SemidirectProduct.inv_left, mul_one, hi] using
      ambient_point k G a e actor hpoint z s

theorem ambient_inner (z : S ⋊[a] B) (hz : z.right = 1) :
    (ambientAction k G a e actor hpoint z).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G (e z.left) (e z.left) := by
  rw [ambientAction_apply, hz, map_one, mul_one]
  exact inner_translation k G (e z.left)

variable (F : End G)
  (hfixed : ∀ s, e s ≫ F.hom.hom = e s)
  (hcomm : ∀ b, (actor b).hom ≫ F = F ≫ (actor b).hom)

include hfixed hcomm in
theorem ambient_commutes (z : S ⋊[a] B) :
    (ambientAction k G a e actor hpoint z).hom ≫ F =
      F ≫ (ambientAction k G a e actor hpoint z).hom := by
  have hi := inner_natural k F (e z.left)
  rw [hfixed] at hi
  change ((actor z.right).hom ≫ (innerHom k G (e z.left)).hom) ≫ F =
    F ≫ ((actor z.right).hom ≫ (innerHom k G (e z.left)).hom)
  rw [Category.assoc, hi, ← Category.assoc, hcomm, Category.assoc]

variable (K : Subgroup (S ⋊[a] B)) (hNK : (EvenDOriginalAmbientFibreR44.normal a) ≤ K) (H : Subgroup K)

def primaryPoints : (EvenDOriginalAmbientFibreR44.normal a).subgroupOf K →* (base k ⟶ G.X) :=
  (e.comp (EvenDOriginalAmbientFibreR44.normalEquiv a).symm.toMonoidHom).comp
    (Subgroup.subgroupOfEquivOfLe hNK).toMonoidHom

def primaryAmbient : H →* Aut G :=
  (ambientAction k G a e actor hpoint).comp (K.subtype.comp H.subtype)

theorem primary_covariance (b : H) (n : (EvenDOriginalAmbientFibreR44.normal a).subgroupOf K) :
    primaryPoints k G a e K hNK n ≫
      (primaryAmbient k G a e actor hpoint K H b).hom.hom.hom =
      primaryPoints k G a e K hNK (SkewLeviFiberProduct.action ((EvenDOriginalAmbientFibreR44.normal a).subgroupOf K) H b n) := by
  change e n.val.val.left ≫ (ambientAction k G a e actor hpoint b.val.val).hom.hom.hom =
    e ((b.val.val * n.val.val * b.val.val⁻¹).left)
  have hn : n.val.val = SemidirectProduct.inl n.val.val.left :=
    SemidirectProduct.ext rfl n.property
  conv_rhs => rw [hn]
  exact ambient_conjugation k G a e actor hpoint b.val.val n.val.val.left

include hfixed in
theorem primary_fixed (n : (EvenDOriginalAmbientFibreR44.normal a).subgroupOf K) :
    primaryPoints k G a e K hNK n ≫ F.hom.hom = primaryPoints k G a e K hNK n :=
  hfixed n.val.val.left

include hfixed hcomm in
theorem primary_commutes (b : H) :
    (primaryAmbient k G a e actor hpoint K H b).hom ≫ F =
      F ≫ (primaryAmbient k G a e actor hpoint K H b).hom :=
  ambient_commutes k G a e actor hpoint F hfixed hcomm b.val.val

theorem primary_inner (m : ((EvenDOriginalAmbientFibreR44.normal a).subgroupOf K ⊓ H : Subgroup K)) :
    (primaryAmbient k G a e actor hpoint K H
      (Subgroup.inclusion inf_le_right m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (primaryPoints k G a e K hNK (Subgroup.inclusion inf_le_left m))
        (primaryPoints k G a e K hNK (Subgroup.inclusion inf_le_left m)) :=
  ambient_inner k G a e actor hpoint m.val.val m.property.1

#check primary_covariance
#check primary_fixed
#check primary_commutes
#check primary_inner
end Feit.TrialityOriginalPrimaryAmbientR51
