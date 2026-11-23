import Feit.MatrixSubalgebraBaseChangeR7

/-! Cancellation of iterated scalar extension for a possibly
noncommutative algebra. The existing linear equivalence becomes an actual
algebra equivalence by its literal inverse pure-tensor multiplication law. -/

noncomputable section
open scoped TensorProduct
namespace Feit.NoncommutativeScalarTowerR7

variable (F L A B : Type*) [CommRing F] [CommRing L] [CommRing A] [Ring B]
  [Algebra F L] [Algebra F A] [Algebra L A] [IsScalarTower F L A] [Algebra F B]

def cancel : A ⊗[L] (L ⊗[F] B) ≃ₐ[A] A ⊗[F] B :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange F L A A B).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

@[simp] theorem cancel_tmul (a : A) (l : L) (b : B) :
    cancel F L A B (a ⊗ₜ[L] (l ⊗ₜ[F] b))=(l • a) ⊗ₜ[F] b :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul F L A a b l

@[simp] theorem cancel_symm_tmul (a : A) (b : B) :
    (cancel F L A B).symm (a ⊗ₜ[F] b)=a ⊗ₜ[L] (1 ⊗ₜ[F] b) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul F L A a b

variable (C : Type*) [CommRing C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

theorem naturality (f : A →ₐ[L] C) (x : A ⊗[L] (L ⊗[F] B)) :
    Algebra.TensorProduct.map (f.restrictScalars F) (AlgHom.id F B) (cancel F L A B x)=
      cancel F L C B (Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[F] B)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul l b =>
      simp only [cancel_tmul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
      change f (l • a) ⊗ₜ[F] b=(l • f a) ⊗ₜ[F] b
      rw [map_smul]

end Feit.NoncommutativeScalarTowerR7
