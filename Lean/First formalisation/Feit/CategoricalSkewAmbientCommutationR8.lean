import Feit.CategoricalSkewAmbientActionR8

/-! The constructed nonsplit action commutes with the actual skew
endomorphism, from the literal subgroup conjugation covariance of psi.
The full-group statement follows the actual cyclic quotient decomposition.
No commutation assertion is assumed for the resulting product action. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.CategoricalSkewAmbientCommutationR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension CategoricalSkewRotationR8
open CategoricalSkewAmbientActionR8 SkewGroupSchemeFixedR8

section Closure
variable {B E : Type*} [Group B] [Group E]
theorem extend_mem (H : Subgroup B) [H.Normal] (a : B) (D : H →* E) (s : E)
    (hconj : D.comp (conjugationAction H a).toMonoidHom=(MulAut.conj s).toMonoidHom.comp D)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤)
    (hpower : s^orderOf (QuotientGroup.mk' H a)=D (powerElement H a))
    (S : Subgroup E) (hD : ∀h,D h∈S) (hs : s∈S) (b : B) :
    extend H a D s hconj hgen hpower b∈S := by
  obtain ⟨x,rfl⟩ := toAmbient_surjective H a hgen b
  rw [extend_toAmbient,toTarget_apply]
  exact S.mul_mem (hD x.left) (S.zpow_mem hs _)
end Closure

def commuting {X : C} (F : End X) : Subgroup (Aut X) where
  carrier := {a | a.hom ≫ F=F ≫ a.hom}
  one_mem' := by change (𝟙 _) ≫ F=F ≫ (𝟙 _); rw [Category.id_comp,Category.comp_id]
  mul_mem' := by
    intro a b ha hb
    change (b.hom ≫ a.hom) ≫ F=F ≫ (b.hom ≫ a.hom)
    change a.hom ≫ F=F ≫ a.hom at ha
    change b.hom ≫ F=F ≫ b.hom at hb
    rw [Category.assoc,ha,←Category.assoc,hb,Category.assoc]
  inv_mem' := by
    intro a ha
    change a.inv ≫ F=F ≫ a.inv
    change a.hom ≫ F=F ≫ a.hom at ha
    exact (SkewEndomorphismNaturalityR8.inverse_square F a a ha.symm).symm

variable (G : C) {B : Type*} [Group B] (H : Subgroup B) [H.Normal]
  (a : B) (K : H →* Aut G) (r : ℕ)
local notation "sigma" => K (powerElement H a)

theorem sigma_commutes (psi : End G)
    (hpsi : ∀h,(K h).hom ≫ psi=psi ≫ (K (conjugationAction H a h)).hom) :
    (sigma).hom ≫ psi=psi ≫ (sigma).hom := by
  have h := hpsi (powerElement H a)
  rw [SkewFixedPointAction.Data.powerElement_conjugation (H:=H) (a:=a)] at h
  exact h

theorem subgroup_commutes (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (psi : End G)
    (hpsi : ∀h,(K h).hom ≫ psi=psi ≫ (K (conjugationAction H a h)).hom) (h : H) :
    (subgroupAction G H a K r h).hom ≫ skewEnd G sigma psi (r+1)=
      skewEnd G sigma psi (r+1) ≫ (subgroupAction G H a K r h).hom := by
  apply Pi.hom_ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [Category.assoc,skew_zero,subgroup_projection_assoc,subgroup_projection,
      Fin.val_zero,Fin.val_last,pow_zero,MulAut.one_apply,skew_zero_assoc]
    have hp : (K ((conjugationAction H a ^ r) h)).hom ≫ psi=
        psi ≫ (K ((conjugationAction H a ^ (r+1)) h)).hom := by
      simpa only [pow_succ',MulAut.mul_apply] using hpsi ((conjugationAction H a ^ r) h)
    have hw : (K ((conjugationAction H a ^ (r+1)) h)).hom ≫ (sigma).inv=
        (sigma).inv ≫ (K h).hom := by
      rw [conjugation_power H a r horder h,map_mul,map_mul,map_inv]
      change ((sigma).inv ≫ (K h).hom ≫ (sigma).hom) ≫ (sigma).inv=(sigma).inv ≫ (K h).hom
      simp only [Category.assoc,(sigma).hom_inv_id,Category.comp_id]
    calc
      _ = Pi.π (fun _ : Fin (r+1)=>G) (Fin.last r) ≫
          ((K ((conjugationAction H a ^ r) h)).hom ≫ psi) ≫ (sigma).inv := by
            simp only [Category.assoc]
      _ = _ := by rw [hp,Category.assoc,hw]
  · simp only [Category.assoc,skew_succ,subgroup_projection_assoc,subgroup_projection,
      Fin.val_castSucc,Fin.val_succ,skew_succ_assoc]
    have hp : (K ((conjugationAction H a ^ j.val) h)).hom ≫ psi=
        psi ≫ (K ((conjugationAction H a ^ (j.val+1)) h)).hom := by
      simpa only [pow_succ',MulAut.mul_apply] using hpsi ((conjugationAction H a ^ j.val) h)
    exact congrArg (fun f : End G=>Pi.π (fun _ : Fin (r+1)=>G) j.castSucc ≫ f) hp

theorem ambient_commutes (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) (psi : End G)
    (hpsi : ∀h,(K h).hom ≫ psi=psi ≫ (K (conjugationAction H a h)).hom) (b : B) :
    (ambientAction G H a K r horder hgen b).hom ≫ skewEnd G sigma psi (r+1)=
      skewEnd G sigma psi (r+1) ≫ (ambientAction G H a K r horder hgen b).hom := by
  exact extend_mem H a (subgroupAction G H a K r) (rotation G sigma r)
    (generator_conjugation G H a K r horder) hgen (generator_power G H a K r horder)
    (commuting (skewEnd G sigma psi (r+1)))
    (subgroup_commutes G H a K r horder psi hpsi)
    (CategoricalSkewRotationR8.commutes_skew G sigma r psi (sigma_commutes G H a K psi hpsi)) b

end Feit.CategoricalSkewAmbientCommutationR8
