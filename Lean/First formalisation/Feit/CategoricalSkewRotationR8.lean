import Feit.SkewEndomorphismNaturalityR8
import Feit.FiniteProductAutomorphismActionR8

/-! Literal invertible skew rotation on a categorical product, its true
power and its relation to the noninvertible polynomial skew endomorphism.
The construction works for group schemes and never inverts Frobenius. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.CategoricalSkewRotationR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open SkewGroupSchemeFixedR8 SkewEndomorphismNaturalityR8
variable (G : C) (sigma : Aut G) (r : ℕ)

def forward : End (product G (r+1)) :=
  Pi.lift (Fin.lastCases (Pi.π (fun _ : Fin (r+1)=>G) 0 ≫ sigma.hom)
    (fun i : Fin r=>Pi.π (fun _ : Fin (r+1)=>G) i.succ))

def backward : End (product G (r+1)) :=
  Pi.lift (Fin.cases (Pi.π (fun _ : Fin (r+1)=>G) (Fin.last r) ≫ sigma.inv)
    (fun i : Fin r=>Pi.π (fun _ : Fin (r+1)=>G) i.castSucc))

@[reassoc] theorem forward_cast (i : Fin r) :
    forward G sigma r ≫ Pi.π (fun _ : Fin (r+1)=>G) i.castSucc =
      Pi.π (fun _ : Fin (r+1)=>G) i.succ := by
  simp only [forward,Pi.lift_π,Fin.lastCases_castSucc]
@[reassoc] theorem forward_last :
    forward G sigma r ≫ Pi.π (fun _ : Fin (r+1)=>G) (Fin.last r) =
      Pi.π (fun _ : Fin (r+1)=>G) 0 ≫ sigma.hom := by
  simp only [forward,Pi.lift_π,Fin.lastCases_last]
@[reassoc] theorem backward_zero :
    backward G sigma r ≫ Pi.π (fun _ : Fin (r+1)=>G) 0 =
      Pi.π (fun _ : Fin (r+1)=>G) (Fin.last r) ≫ sigma.inv := Pi.lift_π _ _
@[reassoc] theorem backward_succ (i : Fin r) :
    backward G sigma r ≫ Pi.π (fun _ : Fin (r+1)=>G) i.succ =
      Pi.π (fun _ : Fin (r+1)=>G) i.castSucc := Pi.lift_π _ _

def rotation : Aut (product G (r+1)) where
  hom := forward G sigma r
  inv := backward G sigma r
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Category.assoc,backward_zero,forward_last_assoc,
        sigma.hom_inv_id,Category.comp_id,Category.id_comp]
    · simp only [Category.assoc,backward_succ,forward_cast,Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    cases i using Fin.lastCases with
    | last => simp only [Category.assoc,forward_last,backward_zero_assoc,
        sigma.inv_hom_id,Category.comp_id,Category.id_comp]
    | cast j => simp only [Category.assoc,forward_cast,backward_succ,Category.id_comp]

theorem power_zero (i : Fin (r+1)) :
    (forward G sigma r ^ i.val : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1)=>G) 0 = Pi.π (fun _ : Fin (r+1)=>G) i := by
  induction i using Fin.induction with
  | zero => simp only [Fin.val_zero,pow_zero,End.one_def,Category.id_comp]
  | succ i ih =>
    change (forward G sigma r ^ i.val : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1)=>G) 0=Pi.π (fun _ : Fin (r+1)=>G) i.castSucc at ih
    rw [Fin.val_succ,pow_succ,End.mul_def,Category.assoc,ih]
    exact forward_cast G sigma r i

theorem full_power_zero :
    (forward G sigma r ^ (r+1) : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1)=>G) 0 = Pi.π (fun _ : Fin (r+1)=>G) 0 ≫ sigma.hom := by
  rw [pow_succ,End.mul_def,Category.assoc]
  have h := power_zero G sigma r (Fin.last r)
  change (forward G sigma r ^ r : End (product G (r+1))) ≫
    Pi.π (fun _ : Fin (r+1)=>G) 0=Pi.π (fun _ : Fin (r+1)=>G) (Fin.last r) at h
  exact (congrArg (fun f=>forward G sigma r ≫ f) h).trans (forward_last G sigma r)

theorem full_power :
    (forward G sigma r ^ (r+1) : End (product G (r+1))) = productMap sigma.hom (r+1) := by
  apply Pi.hom_ext
  intro i
  rw [productMap_projection]
  have hi := power_zero G sigma r i
  calc
    _ = (forward G sigma r ^ (r+1) : End (product G (r+1))) ≫
        (forward G sigma r ^ i.val : End (product G (r+1))) ≫
          Pi.π (fun _ : Fin (r+1)=>G) 0 := by rw [hi]
    _ = (forward G sigma r ^ i.val : End (product G (r+1))) ≫
        (forward G sigma r ^ (r+1) : End (product G (r+1))) ≫
          Pi.π (fun _ : Fin (r+1)=>G) 0 := by
      rw [←Category.assoc,←Category.assoc]
      change (forward G sigma r ^ i.val * forward G sigma r ^ (r+1) :
        End (product G (r+1))) ≫ _ =
        (forward G sigma r ^ (r+1) * forward G sigma r ^ i.val : End (product G (r+1))) ≫ _
      rw [←pow_add,←pow_add,Nat.add_comm i.val (r+1)]
    _ = _ := by rw [full_power_zero,←Category.assoc,hi]

theorem skew_factor (psi : End G) :
    skewEnd G sigma psi (r+1) = productMap psi (r+1) ≫ (rotation G sigma r).inv := by
  apply Pi.hom_ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change _ = (productMap psi (r+1) ≫ backward G sigma r) ≫ _
    simp only [Category.assoc,skew_zero,backward_zero,productMap_projection_assoc]
  · change _ = (productMap psi (r+1) ≫ backward G sigma r) ≫ _
    simp only [Category.assoc,skew_succ,backward_succ,productMap_projection]

theorem diagonal_commutes (psi : End G)
    (hcomm : sigma.hom ≫ psi=psi ≫ sigma.hom) :
    forward G sigma r ≫ productMap psi (r+1) = productMap psi (r+1) ≫ forward G sigma r := by
  apply Pi.hom_ext
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [Category.assoc,productMap_projection,forward_last,forward_last_assoc,
      productMap_projection_assoc]
    rw [hcomm]
  | cast j =>
    simp only [Category.assoc,productMap_projection,forward_cast_assoc,forward_cast,
      productMap_projection_assoc]

theorem commutes_skew (psi : End G)
    (hcomm : sigma.hom ≫ psi=psi ≫ sigma.hom) :
    (rotation G sigma r).hom ≫ skewEnd G sigma psi (r+1) =
      skewEnd G sigma psi (r+1) ≫ (rotation G sigma r).hom := by
  rw [skew_factor]
  have hc := diagonal_commutes G sigma r psi hcomm
  change forward G sigma r ≫ productMap psi (r+1) ≫ (rotation G sigma r).inv =
    (productMap psi (r+1) ≫ (rotation G sigma r).inv) ≫ forward G sigma r
  rw [←Category.assoc,hc,Category.assoc]
  change productMap psi (r+1) ≫ (rotation G sigma r).hom ≫ (rotation G sigma r).inv =
    (productMap psi (r+1) ≫ (rotation G sigma r).inv) ≫ (rotation G sigma r).hom
  rw [Category.assoc]
  exact (congrArg (fun f : End (product G (r+1))=>productMap psi (r+1) ≫ f)
    (rotation G sigma r).hom_inv_id).trans
      (congrArg (fun f : End (product G (r+1))=>productMap psi (r+1) ≫ f)
        (rotation G sigma r).inv_hom_id).symm

end Feit.CategoricalSkewRotationR8
