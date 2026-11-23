import Feit.CyclicEndomorphismFixedR8
import Feit.GroupSchemeIntersectionR8
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! The literal skew cyclic endomorphism and its fixed group scheme.
The wrap is sigma.inv after psi, as in skew_levi.tex 54--68. The hypothesis
psi^r = sigma after F is an equality of actual scheme endomorphisms.
Only the algebraic automorphism sigma is inverted; psi is never inverted.
All fixed objects below are categorical equalizers, retaining scheme structure.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SkewGroupSchemeFixedR8
universe v u
section Categorical
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
variable (G : C) (sigma : Aut G) (psi : End G)
open CyclicEndomorphismFixedR8 (product diagonal diagonal_projection)

def skewEnd : (r : ℕ) → End (product G r)
  | 0 => 1
  | r+1 => Pi.lift (Fin.cases
      (Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) ≫ psi ≫ sigma.inv)
      (fun i : Fin r => Pi.π (fun _ : Fin (r+1) => G) i.castSucc ≫ psi))

@[reassoc] theorem skew_zero (r : ℕ) :
    skewEnd G sigma psi (r+1) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 =
      Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) ≫ psi ≫ sigma.inv :=
  Pi.lift_π _ _

@[reassoc] theorem skew_succ (r : ℕ) (i : Fin r) :
    skewEnd G sigma psi (r+1) ≫ Pi.π (fun _ : Fin (r+1) => G) i.succ =
      Pi.π (fun _ : Fin (r+1) => G) i.castSucc ≫ psi :=
  Pi.lift_π _ _

theorem fixed_coordinates (r : ℕ) {X : C} (f : X ⟶ product G (r+1))
    (hf : f ≫ skewEnd G sigma psi (r+1) = f) (i : Fin (r+1)) :
    f ≫ Pi.π (fun _ : Fin (r+1) => G) i =
      (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^i.val : End G) := by
  induction i using Fin.induction with
  | zero => simp only [Fin.val_zero,pow_zero,End.one_def,Category.comp_id]
  | succ j ih =>
    calc
      f ≫ Pi.π (fun _ : Fin (r+1) => G) j.succ =
          (f ≫ skewEnd G sigma psi (r+1)) ≫ Pi.π (fun _ : Fin (r+1) => G) j.succ := by rw [hf]
      _ = (f ≫ Pi.π (fun _ : Fin (r+1) => G) j.castSucc) ≫ psi := by
        simp only [Category.assoc,skew_succ]
      _ = (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^j.succ.val : End G) := by
        rw [ih]
        simp only [Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def,Category.assoc]

theorem first_fixed (F : End G) (r : ℕ)
    (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom)
    {X : C} (f : X ⟶ product G (r+1)) (hf : f ≫ skewEnd G sigma psi (r+1) = f) :
    (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ F =
      f ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by
  calc
    (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ F =
        (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ (psi^(r+1) : End G) ≫ sigma.inv := by
      rw [hpower]
      simp only [Category.assoc,sigma.hom_inv_id,Category.comp_id]
    _ = (f ≫ Pi.π (fun _ : Fin (r+1) => G) (Fin.last r)) ≫ psi ≫ sigma.inv := by
      rw [fixed_coordinates G sigma psi r f hf (Fin.last r)]
      simp only [Fin.val_last,pow_succ',End.mul_def,Category.assoc]
    _ = (f ≫ skewEnd G sigma psi (r+1)) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by
      simp only [Category.assoc,skew_zero]
    _ = f ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by rw [hf]

theorem diagonal_fixed (F : End G) (r : ℕ)
    (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom)
    {X : C} (f : X ⟶ G) (hf : f ≫ F = f) :
    (f ≫ diagonal G psi (r+1)) ≫ skewEnd G sigma psi (r+1) =
      f ≫ diagonal G psi (r+1) := by
  apply Pi.hom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · calc
      ((f ≫ diagonal G psi (r+1)) ≫ skewEnd G sigma psi (r+1)) ≫
          Pi.π (fun _ : Fin (r+1) => G) 0 = f ≫ (psi^r : End G) ≫ psi ≫ sigma.inv := by
        simp only [Category.assoc,skew_zero,CyclicEndomorphismFixedR8.diagonal_projection_assoc,Fin.val_last]
      _ = f ≫ (psi^(r+1) : End G) ≫ sigma.inv := by
        simp only [pow_succ',End.mul_def,Category.assoc]
      _ = f ≫ F := by rw [hpower]; simp only [Category.assoc,sigma.hom_inv_id,Category.comp_id]
      _ = f := hf
      _ = (f ≫ diagonal G psi (r+1)) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 := by
        simp only [Category.assoc,diagonal_projection,Fin.val_zero,pow_zero,End.one_def,Category.comp_id]
  · simp only [Category.assoc,skew_succ,CyclicEndomorphismFixedR8.diagonal_projection_assoc,
      diagonal_projection,Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def]

theorem reconstruct (r : ℕ) {X : C} (f : X ⟶ product G (r+1))
    (hf : f ≫ skewEnd G sigma psi (r+1) = f) :
    (f ≫ Pi.π (fun _ : Fin (r+1) => G) 0) ≫ diagonal G psi (r+1) = f := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,diagonal_projection]
  exact (fixed_coordinates G sigma psi r f hf i).symm

abbrev fixedProduct (r : ℕ) : C := equalizer (skewEnd G sigma psi r) (𝟙 _)
abbrev fixedGroup (F : End G) : C := equalizer F (𝟙 G)

def first (F : End G) (r : ℕ) (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom) :
    fixedProduct G sigma psi (r+1) ⟶ fixedGroup G F :=
  equalizer.lift (equalizer.ι (skewEnd G sigma psi (r+1)) (𝟙 _) ≫
    Pi.π (fun _ : Fin (r+1) => G) 0) (by
      rw [Category.comp_id]
      apply first_fixed G sigma psi F r hpower
      simpa only [Category.comp_id] using equalizer.condition (skewEnd G sigma psi (r+1)) (𝟙 _))

def diagonalLift (F : End G) (r : ℕ) (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom) :
    fixedGroup G F ⟶ fixedProduct G sigma psi (r+1) :=
  equalizer.lift (equalizer.ι F (𝟙 G) ≫ diagonal G psi (r+1)) (by
    rw [Category.comp_id]
    apply diagonal_fixed G sigma psi F r hpower
    simpa only [Category.comp_id] using equalizer.condition F (𝟙 G))

@[reassoc] theorem first_inclusion (F : End G) (r : ℕ)
    (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom) :
    first G sigma psi F r hpower ≫ equalizer.ι F (𝟙 G) =
      equalizer.ι (skewEnd G sigma psi (r+1)) (𝟙 _) ≫ Pi.π (fun _ : Fin (r+1) => G) 0 :=
  equalizer.lift_ι _ _

@[reassoc] theorem diagonalLift_inclusion (F : End G) (r : ℕ)
    (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom) :
    diagonalLift G sigma psi F r hpower ≫ equalizer.ι (skewEnd G sigma psi (r+1)) (𝟙 _) =
      equalizer.ι F (𝟙 G) ≫ diagonal G psi (r+1) :=
  equalizer.lift_ι _ _

def successorFixedIso (F : End G) (r : ℕ)
    (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom) :
    fixedProduct G sigma psi (r+1) ≅ fixedGroup G F where
  hom := first G sigma psi F r hpower
  inv := diagonalLift G sigma psi F r hpower
  hom_inv_id := by
    apply equalizer.hom_ext
    rw [Category.assoc,diagonalLift_inclusion,←Category.assoc,first_inclusion,Category.id_comp]
    apply reconstruct
    simpa only [Category.comp_id] using equalizer.condition (skewEnd G sigma psi (r+1)) (𝟙 _)
  inv_hom_id := by
    apply equalizer.hom_ext
    rw [Category.assoc,first_inclusion,←Category.assoc,diagonalLift_inclusion,Category.id_comp]
    simp only [Category.assoc,diagonal_projection,Fin.val_zero,pow_zero,End.one_def,Category.comp_id]

def fixedIso (F : End G) (r : ℕ) (hr : 0<r)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    fixedProduct G sigma psi r ≅ fixedGroup G F := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r => exact successorFixedIso G sigma psi F r hpower

theorem fixedIso_first (F : End G) (r : ℕ) (hr : 0<r)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    (fixedIso G sigma psi F r hr hpower).hom ≫ equalizer.ι F (𝟙 G) =
      equalizer.ι (skewEnd G sigma psi r) (𝟙 _) ≫ Pi.π (fun _ : Fin r => G) ⟨0,hr⟩ := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r => exact first_inclusion G sigma psi F r hpower

theorem fixedIso_inverse_component (F : End G) (r : ℕ) (hr : 0<r)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) (i : Fin r) :
    (fixedIso G sigma psi F r hr hpower).inv ≫ equalizer.ι (skewEnd G sigma psi r) (𝟙 _) ≫
      Pi.π (fun _ : Fin r => G) i = equalizer.ι F (𝟙 G) ≫ (psi^i.val : End G) := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r =>
    change diagonalLift G sigma psi F r hpower ≫ _ ≫ _ = _
    rw [←Category.assoc,diagonalLift_inclusion,Category.assoc,diagonal_projection]
end Categorical

section Schemes
variable (K : Type u) [Field K]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

variable (G : Grp (Over (Spec (CommRingCat.of K)))) (sigma : Aut G) (psi F : End G)

/-- The same equalizer as an actual scheme over the original field. -/
def equalizer_over (a : End G) : (equalizer a (𝟙 G)).X ≅ equalizer a.hom.hom (𝟙 G.X) := by
  change (Grp.forget (Over (Spec (CommRingCat.of K)))).obj (equalizer a (𝟙 G)) ≅
    equalizer ((Grp.forget (Over (Spec (CommRingCat.of K)))).map a)
      ((Grp.forget (Over (Spec (CommRingCat.of K)))).map (𝟙 G))
  exact PreservesEqualizer.iso (Grp.forget (Over (Spec (CommRingCat.of K)))) a (𝟙 G)

/-- The actual fixed group schemes, with their group-object structure. -/
def groupFixedIso (r : ℕ) (hr : 0<r) (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    fixedProduct G sigma psi r ≅ fixedGroup G F :=
  fixedIso G sigma psi F r hr hpower

/-- Underlying schemes of the actual fixed group schemes. -/
def schemeFixedIso (r : ℕ) (hr : 0<r) (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    (fixedProduct G sigma psi r).X.left ≅ (fixedGroup G F).X.left :=
  (Grp.forget (Over (Spec (CommRingCat.of K))) ⋙
    Over.forget (Spec (CommRingCat.of K))).mapIso (groupFixedIso K G sigma psi F r hr hpower)

theorem schemeFixedIso_first (r : ℕ) (hr : 0<r)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    (schemeFixedIso K G sigma psi F r hr hpower).hom ≫ (equalizer.ι F (𝟙 G)).hom.hom.left =
      (equalizer.ι (skewEnd G sigma psi r) (𝟙 _)).hom.hom.left ≫
        (Pi.π (fun _ : Fin r => G) ⟨0,hr⟩).hom.hom.left :=
  congrArg (fun f => f.hom.hom.left) (fixedIso_first G sigma psi F r hr hpower)

theorem schemeFixedIso_inverse_component (r : ℕ) (hr : 0<r)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) (i : Fin r) :
    (schemeFixedIso K G sigma psi F r hr hpower).inv ≫
      (equalizer.ι (skewEnd G sigma psi r) (𝟙 _)).hom.hom.left ≫
        (Pi.π (fun _ : Fin r => G) i).hom.hom.left =
      (equalizer.ι F (𝟙 G)).hom.hom.left ≫ (psi^i.val : End G).hom.hom.left :=
  congrArg (fun f => f.hom.hom.left) (fixedIso_inverse_component G sigma psi F r hr hpower i)
end Schemes
end Feit.SkewGroupSchemeFixedR8
