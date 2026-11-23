import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.Fin.Basic

/-! The literal successive-graph equations for varying homogeneous
quotient schemes. Their equalizer is isomorphic to the first quotient by
forward composition. This is a scheme-level construction when specialized
to schemes; no inverse Frobenius or pointwise bijection is invoked. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.SuccessiveQuotientGraphsR8
universe v u
variable {C : Type u} [Category.{v} C] (r : ℕ) (X : Fin (r+1) → C)
variable (step : ∀i : Fin r,X i.castSucc ⟶ X i.succ)

def forward (i : Fin (r+1)) : X 0 ⟶ X i :=
  Fin.induction (𝟙 (X 0)) (fun j h=>h ≫ step j) i

theorem forward_zero : forward r X step 0=𝟙 (X 0) := rfl
theorem forward_succ (i : Fin r) :
    forward r X step i.succ=forward r X step i.castSucc ≫ step i := rfl

variable [HasProduct X] [HasProduct (fun i : Fin r=>X i.succ)]

def later : (∏ᶜ X) ⟶ ∏ᶜ (fun i : Fin r=>X i.succ) := Pi.lift (fun i=>Pi.π X i.succ)
def stepped : (∏ᶜ X) ⟶ ∏ᶜ (fun i : Fin r=>X i.succ) :=
  Pi.lift (fun i=>Pi.π X i.castSucc ≫ step i)
def graph : X 0 ⟶ ∏ᶜ X := Pi.lift (forward r X step)

theorem graph_condition : graph r X step ≫ later r X = graph r X step ≫ stepped r X step := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc,later,stepped,graph,Pi.lift_π]
  rw [←Category.assoc,Pi.lift_π,forward_succ]

variable [HasEqualizer (later r X) (stepped r X step)]

theorem successor_condition (i : Fin r) :
    equalizer.ι (later r X) (stepped r X step) ≫ Pi.π X i.succ =
      (equalizer.ι (later r X) (stepped r X step) ≫ Pi.π X i.castSucc) ≫ step i := by
  have h := congrArg (fun f=>f ≫ Pi.π (fun i : Fin r=>X i.succ) i)
    (equalizer.condition (later r X) (stepped r X step))
  simpa only [later,stepped,Category.assoc,Pi.lift_π] using h

theorem coordinates (i : Fin (r+1)) :
    equalizer.ι (later r X) (stepped r X step) ≫ Pi.π X i =
      (equalizer.ι (later r X) (stepped r X step) ≫ Pi.π X 0) ≫ forward r X step i := by
  induction i using Fin.induction with
  | zero => rw [forward_zero,Category.comp_id]
  | succ i ih => rw [successor_condition,ih,Category.assoc,forward_succ]

def graphIso : X 0 ≅ equalizer (later r X) (stepped r X step) where
  hom := equalizer.lift (graph r X step) (graph_condition r X step)
  inv := equalizer.ι (later r X) (stepped r X step) ≫ Pi.π X 0
  hom_inv_id := by
    rw [←Category.assoc,equalizer.lift_ι]
    exact (Pi.lift_π (forward r X step) 0).trans (forward_zero r X step)
  inv_hom_id := by
    apply equalizer.hom_ext
    simp only [Category.assoc,equalizer.lift_ι,Category.id_comp]
    apply Pi.hom_ext
    intro i
    rw [Category.assoc,Category.assoc,graph,Pi.lift_π,←Category.assoc]
    exact (coordinates r X step i).symm

theorem graphIso_forward (i : Fin (r+1)) :
    (graphIso r X step).hom ≫ equalizer.ι (later r X) (stepped r X step) ≫ Pi.π X i =
      forward r X step i := by
  rw [←Category.assoc]
  change (equalizer.lift (graph r X step) _ ≫ equalizer.ι _ _) ≫ Pi.π X i=_
  rw [equalizer.lift_ι]
  exact Pi.lift_π _ _

end Feit.SuccessiveQuotientGraphsR8
