import Feit.CategoricalSkewRotationR8
import Feit.SkewLeviAmbientAction

/-! The actual nonsplit cyclic extension acts by categorical product
isomorphisms. Subgroup coordinates are the literal conjugates a^i h a^-i;
the generator is rotation and retains its actual power in the subgroup.
This applies directly to group schemes, not merely their rational points. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.CategoricalSkewAmbientActionR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension CategoricalSkewRotationR8
open FiniteProductAutomorphismActionR8
variable (G : C) {B : Type*} [Group B] (H : Subgroup B) [H.Normal]
  (a : B) (K : H →* Aut G) (r : ℕ)
local notation "sigma" => K (powerElement H a)

def coordinateAction (i : Fin (r+1)) : H →* Aut G :=
  K.comp (conjugationAction H a ^ i.val).toMonoidHom

def subgroupAction : H →* Aut (product G (r+1)) :=
  action (fun _ : Fin (r+1)=>G) (coordinateAction G H a K r)

@[reassoc] theorem subgroup_projection (h : H) (i : Fin (r+1)) :
    (subgroupAction G H a K r h).hom ≫ Pi.π (fun _ : Fin (r+1)=>G) i =
      Pi.π (fun _ : Fin (r+1)=>G) i ≫ (K ((conjugationAction H a ^ i.val) h)).hom :=
  action_projection (fun _ : Fin (r+1)=>G) (coordinateAction G H a K r) h i

def underlyingHom (X : C) : Aut X →* End X where
  toFun f := f.hom
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rotation_power_hom :
    (rotation G sigma r ^ (r+1)).hom =
      SkewEndomorphismNaturalityR8.productMap (sigma).hom (r+1) := by
  have hp := (underlyingHom (product G (r+1))).map_pow (rotation G sigma r) (r+1)
  change (rotation G sigma r ^ (r+1)).hom=(forward G sigma r ^ (r+1) : End _) at hp
  exact hp.trans (full_power G sigma r)

theorem subgroup_power_projection (i : Fin (r+1)) :
    (subgroupAction G H a K r (powerElement H a)).hom ≫
      Pi.π (fun _ : Fin (r+1)=>G) i = Pi.π (fun _ : Fin (r+1)=>G) i ≫ (sigma).hom := by
  rw [subgroup_projection,
    SkewFixedPointAction.Data.powerElement_conjugation_pow (H:=H) (a:=a)]

theorem conjugation_power (horder : orderOf (QuotientGroup.mk' H a)=r+1) (h : H) :
    (conjugationAction H a ^ (r+1)) h=powerElement H a*h*(powerElement H a)⁻¹ := by
  rw [←map_pow]
  apply Subtype.ext
  change a^(r+1)*h.val*(a^(r+1))⁻¹=
    a^orderOf (QuotientGroup.mk' H a)*h.val*(a^orderOf (QuotientGroup.mk' H a))⁻¹
  rw [horder]

theorem wrap_intertwines (horder : orderOf (QuotientGroup.mk' H a)=r+1) (h : H) :
    (K h).hom ≫ (sigma).hom = (sigma).hom ≫ (K ((conjugationAction H a ^ (r+1)) h)).hom := by
  rw [conjugation_power H a r horder h,map_mul,map_mul,map_inv]
  change (K h).hom ≫ (sigma).hom = (sigma).hom ≫ ((sigma).inv ≫ ((K h).hom ≫ (sigma).hom))
  simp only [←Category.assoc,(sigma).hom_inv_id,Category.id_comp]

theorem rotation_intertwines (horder : orderOf (QuotientGroup.mk' H a)=r+1) (h : H) :
    (subgroupAction G H a K r h).hom ≫ (rotation G sigma r).hom =
      (rotation G sigma r).hom ≫ (subgroupAction G H a K r (conjugationAction H a h)).hom := by
  apply Pi.hom_ext
  intro i
  cases i using Fin.lastCases with
  | last =>
    change (_ ≫ forward G sigma r) ≫ _ = (forward G sigma r ≫ _) ≫ _
    simp only [Category.assoc,forward_last,subgroup_projection_assoc,subgroup_projection,
      forward_last_assoc,Fin.val_zero,Fin.val_last,pow_zero,MulAut.one_apply]
    have hw := wrap_intertwines G H a K r horder h
    rw [pow_succ] at hw
    exact congrArg (fun f : End G=>Pi.π (fun _ : Fin (r+1)=>G) 0 ≫ f) hw
  | cast j =>
    change (_ ≫ forward G sigma r) ≫ _ = (forward G sigma r ≫ _) ≫ _
    simp only [Category.assoc,forward_cast,subgroup_projection_assoc,subgroup_projection,
      forward_cast_assoc,Fin.val_castSucc,Fin.val_succ,pow_succ]
    rfl

theorem generator_conjugation (horder : orderOf (QuotientGroup.mk' H a)=r+1) :
    (subgroupAction G H a K r).comp (conjugationAction H a).toMonoidHom =
      (MulAut.conj (rotation G sigma r)).toMonoidHom.comp (subgroupAction G H a K r) := by
  apply MonoidHom.ext
  intro h
  apply Aut.ext
  change (subgroupAction G H a K r (conjugationAction H a h)).hom =
    (rotation G sigma r).inv ≫ ((subgroupAction G H a K r h).hom ≫ (rotation G sigma r).hom)
  rw [rotation_intertwines G H a K r horder h]
  rw [←Category.assoc]
  exact ((congrArg
    (fun f : End (product G (r+1))=>f ≫ (subgroupAction G H a K r (conjugationAction H a h)).hom)
    (rotation G sigma r).inv_hom_id).trans
      (Category.id_comp (subgroupAction G H a K r (conjugationAction H a h)).hom)).symm

theorem generator_power (horder : orderOf (QuotientGroup.mk' H a)=r+1) :
    rotation G sigma r ^ orderOf (QuotientGroup.mk' H a)=
      subgroupAction G H a K r (powerElement H a) := by
  apply Aut.ext
  rw [horder,rotation_power_hom]
  apply Pi.hom_ext
  intro i
  rw [SkewEndomorphismNaturalityR8.productMap_projection,subgroup_power_projection]

def ambientAction (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) : B →* Aut (product G (r+1)) :=
  extend H a (subgroupAction G H a K r) (rotation G sigma r)
    (generator_conjugation G H a K r horder) hgen (generator_power G H a K r horder)

theorem ambient_subgroup (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) (h : H) :
    ambientAction G H a K r horder hgen h=subgroupAction G H a K r h :=
  extend_subgroup H a (subgroupAction G H a K r) (rotation G sigma r)
    (generator_conjugation G H a K r horder) hgen (generator_power G H a K r horder) h

theorem ambient_generator (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) :
    ambientAction G H a K r horder hgen a=rotation G sigma r :=
  extend_generator H a (subgroupAction G H a K r) (rotation G sigma r)
    (generator_conjugation G H a K r horder) hgen (generator_power G H a K r horder)

end Feit.CategoricalSkewAmbientActionR8
