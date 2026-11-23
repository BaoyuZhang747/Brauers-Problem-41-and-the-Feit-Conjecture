import Feit.HomogeneousSkewLangTranslationR8
import Feit.GroupSchemeFixedPointActionR8

/-! The actual fixed group of the categorical skew product is identified
with the original rational fixed-point group. Coordinate zero is the
inverse of the literal forward-power tuple. Every equality uses the
actual scheme maps and preserves the same original fixed-point inclusion.
No Frobenius map is inverted, and no action compatibility is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewFixedPointsR8
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeProductNormalizerR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousSkewLangTranslationR8
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (sigma : Aut G) (psi : End G)
local notation "Gs" => (fun _ : Fin (r+1)=>G)
local notation "Skew" => groupMap k (Fin (r+1)) Gs Gs (predecessor r) (ambientStep k r G sigma psi)

 theorem fixed_coordinates (x : base k ⟶ (∏ᶜ Gs).X)
    (hx : x ≫ (Skew).hom.hom=x) (d : Fin (r+1)) :
    pointProjection k (Fin (r+1)) Gs d x =
      pointProjection k (Fin (r+1)) Gs 0 x ≫ (psi^d.val : End G).hom.hom := by
  induction d using Fin.induction with
  | zero =>
    simp only [Fin.val_zero,pow_zero,End.one_def]
    change pointProjection k (Fin (r+1)) Gs 0 x=
      pointProjection k (Fin (r+1)) Gs 0 x ≫ 𝟙 G.X
    exact (Category.comp_id _).symm
  | succ d ih =>
    have h := (fixed_iff k (Fin (r+1)) Gs (predecessor r)
      (ambientStep k r G sigma psi) x).mp hx d.succ
    change pointProjection k (Fin (r+1)) Gs d.castSucc x ≫ psi.hom.hom=
      pointProjection k (Fin (r+1)) Gs d.succ x at h
    rw [←h,ih]
    simp only [Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def]
    change (pointProjection k (Fin (r+1)) Gs 0 x ≫ (psi^d.val : End G).hom.hom) ≫
      psi.hom.hom=pointProjection k (Fin (r+1)) Gs 0 x ≫
        ((psi^d.val : End G).hom.hom ≫ psi.hom.hom)
    exact Category.assoc _ _ _

 theorem reconstruct (x : base k ⟶ (∏ᶜ Gs).X)
    (hx : x ≫ (Skew).hom.hom=x) :
    pointTuple k r G psi (pointProjection k (Fin (r+1)) Gs 0 x)=x := by
  apply underlying_hom_ext k (Fin (r+1)) Gs
  intro d
  exact (pointTuple_coordinate k r G psi _ d).trans
    (fixed_coordinates k r G sigma psi x hx d).symm

variable (F : End G) (hpower : (psi^(r+1) : End G)=F ≫ sigma.hom)

include hpower in
 theorem first_fixed (x : base k ⟶ (∏ᶜ Gs).X)
    (hx : x ≫ (Skew).hom.hom=x) :
    pointProjection k (Fin (r+1)) Gs 0 x ≫ F.hom.hom=
      pointProjection k (Fin (r+1)) Gs 0 x := by
  have h0 := (fixed_iff k (Fin (r+1)) Gs (predecessor r)
    (ambientStep k r G sigma psi) x).mp hx 0
  change pointProjection k (Fin (r+1)) Gs (Fin.last r) x ≫
    (psi ≫ sigma.inv).hom.hom=pointProjection k (Fin (r+1)) Gs 0 x at h0
  rw [fixed_coordinates k r G sigma psi x hx (Fin.last r)] at h0
  have hp : (psi^r : End G) ≫ psi=(psi^(r+1) : End G) := by
    rw [pow_succ',End.mul_def]
  have hw : (psi^r : End G) ≫ psi ≫ sigma.inv=F := by
    rw [←Category.assoc,hp,hpower]
    simp only [Category.assoc,sigma.hom_inv_id,Category.comp_id]
  have hm := congrArg (fun f : G ⟶ G=>
    pointProjection k (Fin (r+1)) Gs 0 x ≫ f.hom.hom) hw
  change pointProjection k (Fin (r+1)) Gs 0 x ≫ (psi^r : End G).hom.hom ≫
    psi.hom.hom ≫ sigma.inv.hom.hom=
      pointProjection k (Fin (r+1)) Gs 0 x ≫ F.hom.hom at hm
  change (pointProjection k (Fin (r+1)) Gs 0 x ≫ (psi^r : End G).hom.hom) ≫
    (psi.hom.hom ≫ sigma.inv.hom.hom)=pointProjection k (Fin (r+1)) Gs 0 x at h0
  rw [Category.assoc] at h0
  exact hm.symm.trans h0

 def fixedIso : fixedPoints k F ≃* fixedPoints k Skew where
  toFun x := ⟨pointTuple k r G psi x.val,
    pointTuple_fixed k r G psi sigma F hpower x.val x.property⟩
  invFun x := ⟨pointProjection k (Fin (r+1)) Gs 0 x.val,
    first_fixed k r G sigma psi F hpower x.val x.property⟩
  left_inv x := Subtype.ext (pointTuple_zero k r G psi x.val)
  right_inv x := Subtype.ext (reconstruct k r G sigma psi x.val x.property)
  map_mul' x y := Subtype.ext ((pointTuple k r G psi).map_mul x.val y.val)

 theorem fixedIso_val (x : fixedPoints k F) :
    (fixedIso k r G sigma psi F hpower x).val=pointTuple k r G psi x.val := rfl

 theorem fixedIso_coordinate (x : fixedPoints k F) (d : Fin (r+1)) :
    pointProjection k (Fin (r+1)) Gs d (fixedIso k r G sigma psi F hpower x).val=
      x.val ≫ (psi^d.val : End G).hom.hom :=
  pointTuple_coordinate k r G psi x.val d

 theorem fixedIso_first (x : fixedPoints k F) :
    pointProjection k (Fin (r+1)) Gs 0 (fixedIso k r G sigma psi F hpower x).val=x.val :=
  pointTuple_zero k r G psi x.val

 theorem fixedIso_symm_val (x : fixedPoints k Skew) :
    ((fixedIso k r G sigma psi F hpower).symm x).val=
      pointProjection k (Fin (r+1)) Gs 0 x.val := rfl

 theorem fixedIso_inclusion :
    (inclusion k Skew).comp (fixedIso k r G sigma psi F hpower).toMonoidHom=
      (pointTuple k r G psi).comp (inclusion k F) := rfl

 theorem fixedIso_symm_inclusion :
    (inclusion k F).comp (fixedIso k r G sigma psi F hpower).symm.toMonoidHom=
      (pointProjection k (Fin (r+1)) Gs 0).comp (inclusion k Skew) := rfl

end Feit.HomogeneousSkewFixedPointsR8
