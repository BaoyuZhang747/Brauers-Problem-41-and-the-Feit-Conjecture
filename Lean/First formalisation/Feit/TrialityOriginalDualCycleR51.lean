import Feit.TrialityOriginalRotatedPointsR51
import Feit.F4ProductFixedPointsR35

/-! The original dual opposite cycle. All coordinate morphisms are positive
Frobenius powers followed by tau. The first coordinate is identified on the
actual F-fixed group, including f=1; no scheme Frobenius inverse is used. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalDualCycleR51
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeProductNormalizerR8
open CyclicEndomorphismFixedR8 (product)
open CategoricalSkewRotationR8 SkewEndomorphismNaturalityR8
open TrialityOriginalRotatedPointsR51 (originalF)
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable (r : ℕ) (G : Grp (Over (Spec (CommRingCat.of k))))
  (tau : Aut G) (Fp : End G)

def dualPhi : End (product G (r+1)) :=
  productMap Fp (r+1) ≫ (rotation G tau r).hom

def dualAlpha (j : Fin (r+1)) : End G :=
  (Fp ^ (r+1-j.val) : End G) ≫ tau.hom

def dualTuple : (base k ⟶ G.X) →* (base k ⟶ (product G (r+1)).X) :=
  GroupSchemeNormTransportR12.pointMap k (Pi.lift (dualAlpha k r G tau Fp))

theorem dual_phi_last :
    dualPhi k r G tau Fp ≫ Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) =
      Pi.π (fun _ : Fin (r+1) => G) 0 ≫ Fp ≫ tau.hom := by
  simp only [dualPhi, rotation, Category.assoc, forward_last,
    productMap_projection_assoc]

theorem dual_phi_cast (j : Fin r) :
    dualPhi k r G tau Fp ≫ Pi.π (fun _ : Fin (r+1) => G) j.castSucc =
      Pi.π (fun _ : Fin (r+1) => G) j.succ ≫ Fp := by
  simp only [dualPhi, rotation, Category.assoc, forward_cast, productMap_projection]

theorem dual_tuple_projection (x : base k ⟶ G.X) (j : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _ => G) j (dualTuple k r G tau Fp x) =
      x ≫ (dualAlpha k r G tau Fp j).hom.hom := by
  have hp := congrArg (fun a : G ⟶ G => a.hom.hom)
    (Pi.lift_π (dualAlpha k r G tau Fp) j)
  change (x ≫ (Pi.lift (dualAlpha k r G tau Fp)).hom.hom) ≫
    (Pi.π (fun _ : Fin (r+1) => G) j).hom.hom = _
  simp only [Grp.comp_hom_hom] at hp
  rw [Category.assoc, hp]

theorem dual_tuple_first (x : fixedPoints k (originalF k r G tau Fp)) :
    pointProjection k (Fin (r+1)) (fun _ => G) 0 (dualTuple k r G tau Fp x.val) =
      x.val := by
  rw [dual_tuple_projection]
  exact x.property

variable (hcomm : tau.hom ≫ Fp = Fp ≫ tau.hom)

include hcomm in
theorem dual_fixed_coordinates (x : base k ⟶ (product G (r+1)).X)
    (hx : x ≫ (dualPhi k r G tau Fp).hom.hom = x) (j : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _ => G) j x =
      pointProjection k (Fin (r+1)) (fun _ => G) 0 x ≫
        (dualAlpha k r G tau Fp j).hom.hom := by
  let q : Fin (r+1) → (base k ⟶ G.X) :=
    fun l => pointProjection k (Fin (r+1)) (fun _ => G) l x
  have hlast : pointAut k tau (pointEnd k Fp (q 0)) = q (Fin.last r) := by
    have hp := congrArg (fun w : product G (r+1) ⟶ G => w.hom.hom)
      (dual_phi_last k r G tau Fp)
    have hh := congrArg (fun w => w ≫
      (Pi.π (fun _ : Fin (r+1) => G) (Fin.last r)).hom.hom) hx
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp] at hh
    exact (Category.assoc _ _ _).trans hh
  have hcast (l : Fin r) : pointEnd k Fp (q l.succ) = q l.castSucc := by
    have hp := congrArg (fun w : product G (r+1) ⟶ G => w.hom.hom)
      (dual_phi_cast k r G tau Fp l)
    have hh := congrArg (fun w => w ≫
      (Pi.π (fun _ : Fin (r+1) => G) l.castSucc).hom.hom) hx
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp] at hh
    exact (Category.assoc _ _ _).trans hh
  let y : SkewFixedPoints.fixedSubgroup
      (SkewFixedPoints.skewF r (pointAut k tau).symm (pointEnd k Fp)) :=
    ⟨fun l => q l.rev, by
      change SkewFixedPoints.skewF r (pointAut k tau).symm
        (pointEnd k Fp) (fun l => q l.rev) = (fun l => q l.rev)
      funext l
      cases l using Fin.cases with
      | zero =>
        change pointAut k tau (pointEnd k Fp (q (Fin.last r).rev)) = q (0 : Fin (r+1)).rev
        simpa only [Fin.rev_last, Fin.rev_zero] using hlast
      | succ l =>
        change pointEnd k Fp (q l.castSucc.rev) = q l.succ.rev
        simpa only [Fin.rev_castSucc, Fin.rev_succ] using hcast l.rev⟩
  have h := SkewFixedPoints.fixed_coordinates r (pointAut k tau).symm
    (pointEnd k Fp) y j.rev
  change q j.rev.rev = (pointEnd k Fp)^[j.rev.val] (q (0 : Fin (r+1)).rev) at h
  simp only [Fin.rev_rev, Fin.rev_zero] at h
  rw [← hlast, F4ProductFixedPointsR35.point_iteration k Fp] at h
  have he : r+1-j.val = j.rev.val+1 := by
    have hj := Fin.add_rev_cast j
    omega
  have hm : (Fp ≫ tau.hom) ≫ (Fp^j.rev.val : End G) = dualAlpha k r G tau Fp j := by
    rw [Category.assoc, power_square tau.hom Fp Fp hcomm, ← Category.assoc]
    simp only [dualAlpha, he, pow_succ, End.mul_def]
  change q j = q 0 ≫ (dualAlpha k r G tau Fp j).hom.hom
  rw [h]
  have hh := congrArg (fun a : End G => q 0 ≫ a.hom.hom) hm
  change ((q 0 ≫ Fp.hom.hom) ≫ tau.hom.hom.hom) ≫
    (Fp^j.rev.val : End G).hom.hom = _
  simpa only [Grp.comp_hom_hom, Category.assoc] using hh

include hcomm in
theorem dual_first_fixed (x : base k ⟶ (product G (r+1)).X)
    (hx : x ≫ (dualPhi k r G tau Fp).hom.hom = x) :
    pointProjection k (Fin (r+1)) (fun _ => G) 0 x ≫
      (originalF k r G tau Fp).hom.hom =
        pointProjection k (Fin (r+1)) (fun _ => G) 0 x := by
  exact (dual_fixed_coordinates k r G tau Fp hcomm x hx 0).symm

include hcomm in
theorem dual_tuple_fixed (x : fixedPoints k (originalF k r G tau Fp)) :
    dualTuple k r G tau Fp x.val ≫ (dualPhi k r G tau Fp).hom.hom =
      dualTuple k r G tau Fp x.val := by
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => G)
  intro j
  cases j using Fin.lastCases with
  | last =>
    have hp := congrArg (fun a : product G (r+1) ⟶ G => a.hom.hom)
      (dual_phi_last k r G tau Fp)
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp, ← Category.assoc]
    change pointProjection k (Fin (r+1)) (fun _ => G) 0
      (dualTuple k r G tau Fp x.val) ≫ (Fp.hom.hom ≫ tau.hom.hom.hom) =
        pointProjection k (Fin (r+1)) (fun _ => G) (Fin.last r)
          (dualTuple k r G tau Fp x.val)
    rw [dual_tuple_first k r G tau Fp x, dual_tuple_projection]
    simp only [dualAlpha, Fin.val_last, show r+1-r=1 by omega, pow_one, Grp.comp_hom_hom]
  | cast j =>
    have hp := congrArg (fun a : product G (r+1) ⟶ G => a.hom.hom)
      (dual_phi_cast k r G tau Fp j)
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp, ← Category.assoc]
    change pointProjection k (Fin (r+1)) (fun _ => G) j.succ
      (dualTuple k r G tau Fp x.val) ≫ Fp.hom.hom =
        pointProjection k (Fin (r+1)) (fun _ => G) j.castSucc
          (dualTuple k r G tau Fp x.val)
    rw [dual_tuple_projection, dual_tuple_projection]
    have hm : dualAlpha k r G tau Fp j.succ ≫ Fp =
        dualAlpha k r G tau Fp j.castSucc := by
      simp only [dualAlpha, Fin.val_succ, Fin.val_castSucc]
      rw [Category.assoc, hcomm, ← Category.assoc]
      rw [show r+1-j.val = (r+1-(j.val+1))+1 by omega]
      simp only [pow_succ', End.mul_def]
    have hh := congrArg (fun a : End G => x.val ≫ a.hom.hom) hm
    simpa only [Grp.comp_hom_hom, Category.assoc] using hh

include hcomm in
theorem dual_reconstruct (x : base k ⟶ (product G (r+1)).X)
    (hx : x ≫ (dualPhi k r G tau Fp).hom.hom = x) :
    dualTuple k r G tau Fp (pointProjection k (Fin (r+1)) (fun _ => G) 0 x) = x := by
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => G)
  intro j
  exact (dual_tuple_projection k r G tau Fp _ j).trans
    (dual_fixed_coordinates k r G tau Fp hcomm x hx j).symm

def fixedEquiv : fixedPoints k (originalF k r G tau Fp) ≃*
    fixedPoints k (dualPhi k r G tau Fp) where
  toFun x := ⟨dualTuple k r G tau Fp x.val, dual_tuple_fixed k r G tau Fp hcomm x⟩
  invFun x := ⟨pointProjection k (Fin (r+1)) (fun _ => G) 0 x.val,
    dual_first_fixed k r G tau Fp hcomm x.val x.property⟩
  left_inv x := Subtype.ext (dual_tuple_first k r G tau Fp x)
  right_inv x := Subtype.ext (dual_reconstruct k r G tau Fp hcomm x.val x.property)
  map_mul' x y := Subtype.ext ((dualTuple k r G tau Fp).map_mul x.val y.val)

theorem fixedEquiv_first (x : fixedPoints k (originalF k r G tau Fp)) :
    pointProjection k (Fin (r+1)) (fun _ => G) 0 (fixedEquiv k r G tau Fp hcomm x).val =
      x.val := dual_tuple_first k r G tau Fp x

theorem fixedEquiv_symm_first (x : fixedPoints k (dualPhi k r G tau Fp)) :
    ((fixedEquiv k r G tau Fp hcomm).symm x).val =
      pointProjection k (Fin (r+1)) (fun _ => G) 0 x.val := rfl

end Feit.TrialityOriginalDualCycleR51
