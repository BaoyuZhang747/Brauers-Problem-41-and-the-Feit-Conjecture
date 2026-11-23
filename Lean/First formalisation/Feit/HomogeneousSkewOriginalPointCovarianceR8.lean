import Feit.HomogeneousSkewLangTranslationR8
import Feit.CategoricalSkewAmbientActionR8
import Feit.GroupSchemeFixedPointActionR8

/-! The actual nonsplit product action agrees with the original finite
group action on its forward-power tuples. Agreement on the source subgroup
and its genuine quotient generator suffices. Full B equivariance is proved;
neither inverse Frobenius nor pointwise detection of scheme maps is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewOriginalPointCovarianceR8
open AlgebraicSchemeActionR8 HomogeneousSkewLangTranslationR8
open CyclicQuotientActionExtension CategoricalSkewAmbientActionR8
open GroupSchemeProductNormalizerR8
variable (k : Type) [Field k] (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable (G : Grp (Over (Spec (CommRingCat.of k)))) (psi : End G)
variable {N B : Type} [Group N] [Group B]
variable (eta : N →* (base k ⟶ G.X)) (phi : B →* MulAut N)
variable (H : Subgroup B) [H.Normal] (a : B) (K : H →* Aut G)
variable (horder : orderOf (QuotientGroup.mk' H a)=r+1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤)
variable (hK : ∀ (h : H) n,eta n ≫ (K h).hom.hom.hom=eta (phi h n))
variable (ha : ∀n,eta n ≫ psi.hom.hom=eta (phi a n))

def tuple : N →* (base k ⟶ (∏ᶜ fun _ : Fin (r+1)=>G).X) :=
  (pointTuple k r G psi).comp eta

theorem tuple_coordinate (n : N) (d : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _=>G) d (tuple k r G psi eta n)=
      eta n ≫ (psi^d.val : End G).hom.hom :=
  pointTuple_coordinate k r G psi (eta n) d

include ha in
theorem power_point (n : N) (t : ℕ) :
    eta n ≫ (psi^t : End G).hom.hom=eta ((phi a^t) n) := by
  induction t with
  | zero =>
    simp only [pow_zero,End.one_def,MulAut.one_apply]
    change eta n ≫ 𝟙 G.X=eta n
    exact Category.comp_id _
  | succ t ih =>
    rw [pow_succ',End.mul_def]
    change eta n ≫ ((psi^t : End G).hom.hom ≫ psi.hom.hom)=_
    rw [←Category.assoc,ih,ha]
    rw [pow_succ',MulAut.mul_apply]

theorem conjugated_action (t : ℕ) (h : H) (n : N) :
    phi (((conjugationAction H a ^ t) h : H) : B) ((phi a^t) n)=
      (phi a^t) (phi h n) := by
  have hc : (((conjugationAction H a ^ t) h : H) : B)=a^t*h.val*(a^t)⁻¹ := by
    rw [←map_pow]
    rfl
  rw [hc,map_mul,map_mul,map_inv,map_pow]
  simp only [MulAut.mul_apply,MulAut.inv_apply,MulEquiv.symm_apply_apply]

include hK ha in
theorem subgroup_covariance (h : H) (n : N) :
    tuple k r G psi eta n ≫ (subgroupAction G H a K r h).hom.hom.hom=
      tuple k r G psi eta (phi h n) := by
  apply underlying_hom_ext k (Fin (r+1)) (fun _=>G)
  intro d
  have hp := congrArg (fun f=>f.hom.hom) (subgroup_projection G H a K r h d)
  change (subgroupAction G H a K r h).hom.hom.hom ≫
      (Pi.π (fun _ : Fin (r+1)=>G) d).hom.hom=
    (Pi.π (fun _ : Fin (r+1)=>G) d).hom.hom ≫
      (K ((conjugationAction H a ^ d.val) h)).hom.hom.hom at hp
  rw [Category.assoc,hp,←Category.assoc]
  change pointProjection k (Fin (r+1)) (fun _=>G) d (tuple k r G psi eta n) ≫
      (K ((conjugationAction H a ^ d.val) h)).hom.hom.hom=
    pointProjection k (Fin (r+1)) (fun _=>G) d (tuple k r G psi eta (phi h n))
  rw [tuple_coordinate,tuple_coordinate,power_point k G psi eta phi a ha,
    power_point k G psi eta phi a ha,hK,conjugated_action phi H a]

include hK ha horder in
theorem generator_covariance (n : N) :
    tuple k r G psi eta n ≫
      (CategoricalSkewRotationR8.rotation G (K (powerElement H a)) r).hom.hom.hom=
      tuple k r G psi eta (phi a n) := by
  apply underlying_hom_ext k (Fin (r+1)) (fun _=>G)
  intro d
  cases d using Fin.lastCases with
  | last =>
    have hp := congrArg (fun f=>f.hom.hom)
      (CategoricalSkewRotationR8.forward_last G (K (powerElement H a)) r)
    change (CategoricalSkewRotationR8.rotation G (K (powerElement H a)) r).hom.hom.hom ≫
        (Pi.π (fun _ : Fin (r+1)=>G) (Fin.last r)).hom.hom=
      (Pi.π (fun _ : Fin (r+1)=>G) 0).hom.hom ≫
        (K (powerElement H a)).hom.hom.hom at hp
    rw [Category.assoc,hp,←Category.assoc]
    change pointProjection k (Fin (r+1)) (fun _=>G) 0 (tuple k r G psi eta n) ≫
        (K (powerElement H a)).hom.hom.hom=
      pointProjection k (Fin (r+1)) (fun _=>G) (Fin.last r) (tuple k r G psi eta (phi a n))
    rw [tuple_coordinate,tuple_coordinate]
    simp only [Fin.val_zero,Fin.val_last,pow_zero,End.one_def]
    change (eta n ≫ 𝟙 G.X) ≫ (K (powerElement H a)).hom.hom.hom=
      eta (phi a n) ≫ (psi^r : End G).hom.hom
    rw [Category.comp_id,hK,power_point k G psi eta phi a ha]
    change eta (phi (a^orderOf (QuotientGroup.mk' H a)) n)=eta ((phi a^r) (phi a n))
    rw [horder,map_pow,pow_succ,MulAut.mul_apply]
  | cast d =>
    have hp := congrArg (fun f=>f.hom.hom)
      (CategoricalSkewRotationR8.forward_cast G (K (powerElement H a)) r d)
    change (CategoricalSkewRotationR8.rotation G (K (powerElement H a)) r).hom.hom.hom ≫
        (Pi.π (fun _ : Fin (r+1)=>G) d.castSucc).hom.hom=
      (Pi.π (fun _ : Fin (r+1)=>G) d.succ).hom.hom at hp
    rw [Category.assoc,hp]
    change pointProjection k (Fin (r+1)) (fun _=>G) d.succ (tuple k r G psi eta n)=
      pointProjection k (Fin (r+1)) (fun _=>G) d.castSucc (tuple k r G psi eta (phi a n))
    rw [tuple_coordinate,tuple_coordinate,power_point k G psi eta phi a ha,
      power_point k G psi eta phi a ha]
    simp only [Fin.val_succ,Fin.val_castSucc,pow_succ,MulAut.mul_apply]

include hK ha in
theorem covariance (b : B) (n : N) :
    tuple k r G psi eta n ≫ (ambientAction G H a K r horder hgen b).hom.hom.hom=
      tuple k r G psi eta (phi b n) := by
  let act := GroupSchemeFixedPointActionR8.pointAction k (ambientAction G H a K r horder hgen)
  let P := (intertwiningPairs (tuple k r G psi eta)).comap (phi.prod act)
  have hh (h : H) : (h : B)∈P := by
    intro x
    change tuple k r G psi eta (phi h x)=
      tuple k r G psi eta x ≫ (ambientAction G H a K r horder hgen h).hom.hom.hom
    rw [ambient_subgroup]
    exact (subgroup_covariance k r G psi eta phi H a K hK ha h x).symm
  have hga : a∈P := by
    intro x
    change tuple k r G psi eta (phi a x)=
      tuple k r G psi eta x ≫ (ambientAction G H a K r horder hgen a).hom.hom.hom
    rw [ambient_generator]
    exact (generator_covariance k r G psi eta phi H a K horder hK ha x).symm
  have hb : b∈P := by
    obtain ⟨x,rfl⟩ := toAmbient_surjective H a hgen b
    change (x.left:B)*a^Multiplicative.toAdd x.right∈P
    exact P.mul_mem (hh x.left) (P.zpow_mem hga _)
  exact (hb n).symm

end Feit.HomogeneousSkewOriginalPointCovarianceR8
