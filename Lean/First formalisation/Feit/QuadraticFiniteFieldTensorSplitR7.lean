import Feit.QuadraticFrobeniusDescentR2
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Prod

/-! The actual quadratic finite-field algebra splits over the SAME specified
embedding. The two coordinates are that embedding and its genuine Frobenius
conjugate. No splitting or isometry is supplied as an input. -/

noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticFiniteFieldTensorSplitR7
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    (L : Type*) [Field L] [Algebra F L] (e : K →ₐ[F] L)

/-- The two actual embeddings, extended by the left scalar factor. -/
def leftHom : L ⊗[F] K →ₐ[L] L × L :=
  AlgHom.liftEquiv F L K (L × L) (e.prod (e.comp (sigma F K hquad).toAlgHom))

@[simp] theorem leftHom_tmul (a : L) (u : K) :
    leftHom F K hquad L e (a ⊗ₜ[F] u) =
      (a * e u, a * e (sigma F K hquad u)) := rfl

/-- A genuinely moved quadratic scalar separates the two coordinates. -/
theorem leftHom_surjective : Function.Surjective (leftHom F K hquad L e) := by
  obtain ⟨u, hu⟩ := QuadraticFrobeniusDescentR2.exists_moved_scalar F K hquad
  have hd : e u - e (sigma F K hquad u) ≠ 0 := by
    exact sub_ne_zero.mpr (fun h => hu (e.injective h).symm)
  rintro ⟨x, y⟩
  let b : L := (x - y) / (e u - e (sigma F K hquad u))
  let a : L := x - b * e u
  refine ⟨a ⊗ₜ[F] (1 : K) + b ⊗ₜ[F] u, ?_⟩
  rw [map_add, leftHom_tmul, leftHom_tmul]
  apply Prod.ext
  · simp [a]
  · simp only [Prod.snd_add, map_one, mul_one]
    dsimp [a, b]
    field_simp
    ring

/-- Both sides have dimension two over the given target field. -/
theorem leftHom_injective : Function.Injective (leftHom F K hquad L e) := by
  let : FiniteDimensional F K := finiteDimensional F K hquad
  have hd : Module.finrank L (L ⊗[F] K) = Module.finrank L (L × L) := by
    rw [Module.finrank_baseChange, Module.finrank_prod, hquad]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    (leftHom_surjective F K hquad L e)

/-- The concrete split algebra in the conventional left-base-change order. -/
def leftEquiv : L ⊗[F] K ≃ₐ[L] L × L :=
  AlgEquiv.ofBijective (leftHom F K hquad L e)
    ⟨leftHom_injective F K hquad L e, leftHom_surjective F K hquad L e⟩

@[simp] theorem leftEquiv_tmul (a : L) (u : K) :
    leftEquiv F K hquad L e (a ⊗ₜ[F] u) =
      (a * e u, a * e (sigma F K hquad u)) := rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The requested quadratic tensor algebra, with its right L-algebra structure. -/
def equiv : K ⊗[F] L ≃ₐ[L] L × L :=
  (Algebra.TensorProduct.commRight F L K).symm.trans (leftEquiv F K hquad L e)

@[simp] theorem equiv_tmul (u : K) (a : L) :
    equiv F K hquad L e (u ⊗ₜ[F] a) =
      (e u * a, e (sigma F K hquad u) * a) := by
  change (a * e u, a * e (sigma F K hquad u)) = _
  simp only [mul_comm]

/-- The actual quadratic involution, extended trivially over the target field. -/
def involution : K ⊗[F] L ≃ₐ[L] K ⊗[F] L :=
  ((Algebra.TensorProduct.commRight F L K).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (sigma F K hquad))).trans
      (Algebra.TensorProduct.commRight F L K)

@[simp] theorem involution_tmul (u : K) (a : L) :
    involution F K hquad L (u ⊗ₜ[F] a) = sigma F K hquad u ⊗ₜ[F] a := rfl

/-- Quadratic conjugation becomes the literal swap of the two coordinates. -/
theorem equiv_involution (x : K ⊗[F] L) :
    equiv F K hquad L e (involution F K hquad L x) =
      Prod.swap (equiv F K hquad L e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u a => simp only [involution_tmul, equiv_tmul, sigma_involutive F K hquad u, Prod.swap_prod_mk]
  | add x y hx hy =>
    simpa only [map_add, Prod.swap_add] using congrArg₂ (· + ·) hx hy

end Feit.QuadraticFiniteFieldTensorSplitR7
