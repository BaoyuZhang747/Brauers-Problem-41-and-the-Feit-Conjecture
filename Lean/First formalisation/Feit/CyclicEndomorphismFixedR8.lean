import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.Data.Fin.Basic

/-! A cyclic endomorphism of a genuine finite categorical product.
Its fixed object is the equalizer with the identity, not a set of points.
Only forward powers of the original endomorphism occur. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.CyclicEndomorphismFixedR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
variable (G : C) (psi : End G)

abbrev product (r : ℕ) : C := ∏ᶜ (fun _ : Fin r => G)

def cyclicEnd : (r : ℕ) → End (product G r)
  | 0 => 1
  | r+1 => Pi.lift (Fin.cases
      (Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) ≫ psi)
      (fun i : Fin r => Pi.π (fun _ : Fin (r+1) => G) i.castSucc ≫ psi))

@[reassoc] theorem cyclic_zero (r : ℕ) :
    cyclicEnd G psi (r+1) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 =
      Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) ≫ psi :=
  Pi.lift_π _ _

@[reassoc] theorem cyclic_succ (r : ℕ) (i : Fin r) :
    cyclicEnd G psi (r+1) ≫ Pi.π (fun _ : Fin (r+1) => G) i.succ =
      Pi.π (fun _ : Fin (r+1) => G) i.castSucc ≫ psi :=
  Pi.lift_π _ _

def diagonal (r : ℕ) : G ⟶ product G r :=
  Pi.lift (fun i : Fin r => (psi^i.val : End G))

@[reassoc] theorem diagonal_projection (r : ℕ) (i : Fin r) :
    diagonal G psi r ≫ Pi.π (fun _ : Fin r => G) i = (psi^i.val : End G) :=
  Pi.lift_π _ _

theorem diagonal_fixed (r : ℕ) {X : C} (f : X ⟶ G)
    (hf : f ≫ (psi^(r+1) : End G) = f) :
    (f ≫ diagonal G psi (r+1)) ≫ cyclicEnd G psi (r+1) =
      f ≫ diagonal G psi (r+1) := by
  apply Pi.hom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · calc
      ((f ≫ diagonal G psi (r+1)) ≫ cyclicEnd G psi (r+1)) ≫
          Pi.π (fun _ : Fin (r+1) => G) 0 = f ≫ (psi^r : End G) ≫ psi := by
            simp only [Category.assoc,cyclic_zero,diagonal_projection_assoc,Fin.val_last]
      _ = f ≫ (psi^(r+1) : End G) := by rw [pow_succ',End.mul_def]
      _ = f := hf
      _ = (f ≫ diagonal G psi (r+1)) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by
        simp only [Category.assoc,diagonal_projection,Fin.val_zero,pow_zero,End.one_def,Category.comp_id]
  · simp only [Category.assoc,cyclic_succ,diagonal_projection_assoc,diagonal_projection,
      Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def]

theorem fixed_coordinates (r : ℕ) {X : C} (f : X ⟶ product G (r+1))
    (hf : f ≫ cyclicEnd G psi (r+1) = f) (i : Fin (r+1)) :
    f ≫ Pi.π (fun _ : Fin (r+1) => G) i =
      (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^i.val : End G) := by
  induction i using Fin.induction with
  | zero => simp only [Fin.val_zero,pow_zero,End.one_def,Category.comp_id]
  | succ j ih =>
    calc
      f ≫ Pi.π (fun _ : Fin (r+1) => G) j.succ =
          (f ≫ cyclicEnd G psi (r+1)) ≫ Pi.π (fun _ : Fin (r+1) => G) j.succ := by rw [hf]
      _ = (f ≫ Pi.π (fun _ : Fin (r+1) => G) j.castSucc) ≫ psi := by
        simp only [Category.assoc,cyclic_succ]
      _ = (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^j.succ.val : End G) := by
        rw [ih]
        simp only [Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def,Category.assoc]

theorem first_fixed (r : ℕ) {X : C} (f : X ⟶ product G (r+1))
    (hf : f ≫ cyclicEnd G psi (r+1) = f) :
    (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^(r+1) : End G) =
      f ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by
  calc
    (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^(r+1) : End G) =
        (f ≫ Pi.π (fun _ : Fin (r+1) => G) (Fin.last r)) ≫ psi := by
      rw [fixed_coordinates G psi r f hf (Fin.last r)]
      simp only [Fin.val_last,pow_succ',End.mul_def,Category.assoc]
    _ = (f ≫ cyclicEnd G psi (r+1)) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by
      simp only [Category.assoc,cyclic_zero]
    _ = f ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by rw [hf]

theorem reconstruct (r : ℕ) {X : C} (f : X ⟶ product G (r+1))
    (hf : f ≫ cyclicEnd G psi (r+1) = f) :
    (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ diagonal G psi (r+1) = f := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,diagonal_projection]
  exact (fixed_coordinates G psi r f hf i).symm

abbrev fixedProduct (r : ℕ) : C := equalizer (cyclicEnd G psi r) (𝟙 _)
abbrev fixedPower (r : ℕ) : C := equalizer (psi^r : End G) (𝟙 G)

def first (r : ℕ) : fixedProduct G psi (r+1) ⟶ fixedPower G psi (r+1) :=
  equalizer.lift (equalizer.ι (cyclicEnd G psi (r+1)) (𝟙 _) ≫
    Pi.π (fun _ : Fin (r+1) => G) 0) (by
      rw [Category.comp_id]
      apply first_fixed
      simpa only [Category.comp_id] using equalizer.condition (cyclicEnd G psi (r+1)) (𝟙 _))

def diagonalLift (r : ℕ) : fixedPower G psi (r+1) ⟶ fixedProduct G psi (r+1) :=
  equalizer.lift (equalizer.ι (psi^(r+1) : End G) (𝟙 _) ≫ diagonal G psi (r+1)) (by
    rw [Category.comp_id]
    apply diagonal_fixed
    simpa only [Category.comp_id] using equalizer.condition (psi^(r+1) : End G) (𝟙 _))

@[reassoc] theorem first_inclusion (r : ℕ) :
    first G psi r ≫ equalizer.ι (psi^(r+1) : End G) (𝟙 _) =
      equalizer.ι (cyclicEnd G psi (r+1)) (𝟙 _) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 :=
  equalizer.lift_ι _ _

@[reassoc] theorem diagonalLift_inclusion (r : ℕ) :
    diagonalLift G psi r ≫ equalizer.ι (cyclicEnd G psi (r+1)) (𝟙 _) =
      equalizer.ι (psi^(r+1) : End G) (𝟙 _) ≫ diagonal G psi (r+1) :=
  equalizer.lift_ι _ _

def successorFixedIso (r : ℕ) : fixedProduct G psi (r+1) ≅ fixedPower G psi (r+1) where
  hom := first G psi r
  inv := diagonalLift G psi r
  hom_inv_id := by
    apply equalizer.hom_ext
    rw [Category.assoc,diagonalLift_inclusion,←Category.assoc,first_inclusion,Category.id_comp]
    apply reconstruct
    simpa only [Category.comp_id] using equalizer.condition (cyclicEnd G psi (r+1)) (𝟙 _)
  inv_hom_id := by
    apply equalizer.hom_ext
    rw [Category.assoc,first_inclusion,←Category.assoc,diagonalLift_inclusion,Category.id_comp]
    simp only [Category.assoc,diagonal_projection,Fin.val_zero,pow_zero,End.one_def,Category.comp_id]

def fixedIso (r : ℕ) (hr : 0<r) : fixedProduct G psi r ≅ fixedPower G psi r := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r => exact successorFixedIso G psi r

theorem fixedIso_first (r : ℕ) (hr : 0<r) :
    (fixedIso G psi r hr).hom ≫ equalizer.ι (psi^r : End G) (𝟙 _) =
      equalizer.ι (cyclicEnd G psi r) (𝟙 _) ≫ Pi.π (fun _ : Fin r => G) ⟨0,hr⟩ := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r => exact first_inclusion G psi r

theorem fixedIso_inverse_component (r : ℕ) (hr : 0<r) (i : Fin r) :
    (fixedIso G psi r hr).inv ≫ equalizer.ι (cyclicEnd G psi r) (𝟙 _) ≫
      Pi.π (fun _ : Fin r => G) i = equalizer.ι (psi^r : End G) (𝟙 _) ≫ (psi^i.val : End G) := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r =>
    change diagonalLift G psi r ≫ _ ≫ _ = _
    rw [←Category.assoc,diagonalLift_inclusion,Category.assoc,diagonal_projection]

end Feit.CyclicEndomorphismFixedR8
