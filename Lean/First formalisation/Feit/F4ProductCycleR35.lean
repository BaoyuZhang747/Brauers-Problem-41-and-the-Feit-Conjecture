import Feit.CategoricalSkewRotationR8
import Feit.FixedFrobeniusRestrictionR6
import Lean.Elab.Tactic.Omega

/-! The literal untwisted coordinate cycle used in the original F4 product.
The fixed tuple uses only positive powers of delta. No inverse of delta is
used as a morphism. The inverse below is only a coordinate permutation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.F4ProductCycleR35
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open CategoricalSkewRotationR8 SkewEndomorphismNaturalityR8
variable (G : C) (delta : End G) (r : ℕ)

def cycle : Aut (product G (r+1)) := rotation G ((1 : Aut G)) r

def frobenius : End (product G (r+1)) :=
  productMap delta (r+1) ≫ (cycle G r).hom

/-- Its coordinate zero is delta^t; on the finite fixed group this is the
original point. All other coordinates are delta^(t-1),...,delta. -/
def descending : G ⟶ product G (r+1) :=
  Pi.lift (fun i : Fin (r+1) => (delta ^ (r+1-i.val) : End G))

@[reassoc] theorem descending_projection (i : Fin (r+1)) :
    descending G delta r ≫ Pi.π (fun _ : Fin (r+1) => G) i =
      (delta ^ (r+1-i.val) : End G) := Pi.lift_π _ _

theorem cycle_period : cycle G r ^ (r+1) = 1 := by
  apply Aut.ext
  have hp := (Aut.toEnd (product G (r+1))).map_pow (cycle G r) (r+1)
  change (cycle G r ^ (r+1)).hom =
    (forward G ((1 : Aut G)) r ^ (r+1) : End _) at hp
  rw [hp, full_power]
  change productMap (𝟙 G) (r+1) = 𝟙 _
  apply Pi.hom_ext
  intro i
  simp only [productMap_projection, Category.comp_id, Category.id_comp]

theorem backward_period : (cycle G r)⁻¹ ^ (r+1) = 1 := by
  rw [inv_pow, cycle_period, inv_one]

theorem diagonal_power (n : ℕ) :
    (End.of (productMap delta (r+1))) ^ n = productMap (delta^n) (r+1) := by
  apply Pi.hom_ext
  intro i
  rw [productMap_projection]
  exact (power_square (Pi.π (fun _ : Fin (r+1) => G) i)
    (End.of (productMap delta (r+1))) delta
      (productMap_projection delta (r+1) i).symm n).symm

/-- The actual product endomorphism has the original Frobenius as its t-th
power. This is a morphism identity, before taking rational points. -/
theorem frobenius_period :
    frobenius G delta r ^ (r+1) = productMap (delta^(r+1)) (r+1) := by
  have hD := diagonal_commutes G ((1 : Aut G)) r delta (by
    change (𝟙 G) ≫ delta = delta ≫ 𝟙 G
    simp only [Category.id_comp, Category.comp_id])
  have hc : Commute ((Aut.toEnd (product G (r+1))) (cycle G r))
      (End.of (productMap delta (r+1))) := hD.symm
  have ht : ((Aut.toEnd (product G (r+1))) (cycle G r)) ^ (r+1) = 1 := by
    have h := (Aut.toEnd (product G (r+1))).map_pow (cycle G r) (r+1)
    rw [cycle_period, map_one] at h
    exact h.symm
  change (((Aut.toEnd (product G (r+1))) (cycle G r)) *
    End.of (productMap delta (r+1))) ^ (r+1) = _
  rw [hc.mul_pow, ht, one_mul, diagonal_power]

def rotationAction : Multiplicative (ZMod (r+1)) →* Aut (product G (r+1)) :=
  FixedFrobeniusRestrictionR6.cyclicHom (r+1) (cycle G r)⁻¹
    (backward_period G r)

theorem rotationAction_nat (k : ℕ) :
    rotationAction G r (Multiplicative.ofAdd (k : ZMod (r+1))) =
      (cycle G r)⁻¹ ^ k :=
  FixedFrobeniusRestrictionR6.cyclicHom_nat _ _ _ _

theorem backward_commutes :
    (cycle G r).inv ≫ frobenius G delta r =
      frobenius G delta r ≫ (cycle G r).inv := by
  have hD : (cycle G r).hom ≫ productMap delta (r+1) =
      productMap delta (r+1) ≫ (cycle G r).hom :=
    diagonal_commutes G ((1 : Aut G)) r delta (by
      change (𝟙 G) ≫ delta = delta ≫ 𝟙 G
      simp only [Category.id_comp, Category.comp_id])
  have hI := inverse_square (productMap delta (r+1))
    (cycle G r) (cycle G r) hD.symm
  unfold frobenius
  calc
    _ = (productMap delta (r+1) ≫ (cycle G r).inv) ≫ (cycle G r).hom := by
      rw [← Category.assoc, ← hI]
    _ = productMap delta (r+1) := by
      rw [Category.assoc, (cycle G r).inv_hom_id, Category.comp_id]
    _ = _ := by
      rw [Category.assoc, (cycle G r).hom_inv_id, Category.comp_id]

theorem fixed_first {X : C} (f : X ⟶ G)
    (hf : f ≫ (delta^(r+1) : End G) = f) :
    (f ≫ descending G delta r) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 = f := by
  simpa only [Category.assoc, descending_projection, Fin.val_zero,
    Nat.sub_zero] using hf

theorem descending_fixed {X : C} (f : X ⟶ G)
    (hf : f ≫ (delta^(r+1) : End G) = f) :
    (f ≫ descending G delta r) ≫ frobenius G delta r =
      f ≫ descending G delta r := by
  apply Pi.hom_ext
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [frobenius, cycle, rotation, Category.assoc, forward_last,
      productMap_projection, descending_projection_assoc, descending_projection,
      show (1 : Aut G).hom = 𝟙 G from rfl,
      Category.comp_id, Fin.val_zero, Fin.val_last, Nat.sub_zero]
    rw [show r+1-r=1 by omega, pow_one, ← Category.assoc, hf]
  | cast j =>
    simp only [frobenius, cycle, rotation, Category.assoc, forward_cast,
      productMap_projection, descending_projection_assoc, descending_projection,
      Fin.val_castSucc, Fin.val_succ]
    rw [show r+1-j.val = (r+1-(j.val+1))+1 by omega, pow_succ', End.mul_def]

/-- Backward rotation of the fixed tuple is positive delta on its parameter. -/
theorem descending_backward {X : C} (f : X ⟶ G)
    (hf : f ≫ (delta^(r+1) : End G) = f) :
    (f ≫ delta) ≫ descending G delta r =
      (f ≫ descending G delta r) ≫ (cycle G r).inv := by
  apply Pi.hom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [cycle, rotation, Category.assoc, backward_zero,
      descending_projection_assoc, descending_projection,
      show (1 : Aut G).inv = 𝟙 G from rfl, Category.comp_id,
      Fin.val_zero, Fin.val_last, Nat.sub_zero]
    rw [show r+1-r=1 by omega, pow_one]
    have hp : delta ≫ (delta^(r+1) : End G) =
        (delta^(r+1) : End G) ≫ delta := by
      change delta^(r+1)*delta=delta*delta^(r+1)
      rw [← pow_succ, ← pow_succ']
    rw [hp, ← Category.assoc, hf]
  · simp only [cycle, rotation, Category.assoc, backward_succ,
      descending_projection_assoc, descending_projection, Fin.val_castSucc, Fin.val_succ]
    rw [show r+1-j.val = (r+1-(j.val+1))+1 by omega, pow_succ, End.mul_def]

end Feit.F4ProductCycleR35
