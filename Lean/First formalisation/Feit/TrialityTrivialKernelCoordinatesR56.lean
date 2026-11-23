import Feit.CoinducedSupportedExtensionR16
import Feit.CarterCoefficientSupportSpaceR16

/-! Explicit scalar kernels on the SAME literal one-coordinate trivial source.
The operator is constructed by finite-index induction/coinduction, not supplied.
This supplies the carrier and support identification needed to transport the
published triality convolution basis. Multiplication/normalized basis and the
original algebraic/Weyl interpretation are separate remaining obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialKernelCoordinatesR56
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedSupportedExtensionR16 CarterCoefficientSupportSpaceR16

variable {G : Type*} [Group G] (P : Subgroup G) [P.FiniteIndex]
local notation "V" => Fin 1 → ℂ
local notation "X" => Representation.trivial ℂ P V
local notation "R" => coind P.subtype X
local notation "End" => IntertwiningMap R R

/-- Scalar functions on the literal subgroup double cosets. -/
def kernelSpace : Submodule ℂ (G → ℂ) where
  carrier := {c | (∀ (p : P) x, c ((p : G) * x) = c x) ∧
    ∀ (p : P) x, c (x * (p : G)) = c x}
  zero_mem' := ⟨by intros; rfl, by intros; rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨by intro p x; change a _ + b _ = _; rw [ha.1, hb.1]; rfl,
      by intro p x; change a _ + b _ = _; rw [ha.2, hb.2]; rfl⟩
  smul_mem' := by
    intro a c hc
    exact ⟨by intro p x; change a • c _ = _; rw [hc.1]; rfl,
      by intro p x; change a • c _ = _; rw [hc.2]; rfl⟩

def inducingMap (c : kernelSpace P) : IntertwiningMap X ((R).comp P.subtype) where
  toLinearMap :=
    { toFun := fun v => ⟨fun x => c.val x • v, by
        intro p x
        change c.val ((p : G) * x) • v = c.val x • v
        rw [c.property.1]⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext x
        exact smul_add _ _ _
      map_smul' := by
        intro a v
        apply Subtype.ext
        funext x
        exact smul_comm _ _ _ }
  isIntertwining' := by
    intro p
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change c.val x • v = c.val (x * (p : G)) • v
    rw [c.property.2]

def operator (c : kernelSpace P) : End :=
  extend P X R (inducingMap P c)

theorem kernel_operator (c : kernelSpace P) (x : G) (v : V) :
    kernel P X (operator P c) x v = c.val x • v := by
  change (extend P X R (inducingMap P c) (supportedUnit P X v)).val x = _
  rw [extend_supportedUnit]
  rfl

def scalarKernel (A : End) : kernelSpace P :=
  ⟨fun x => kernel P X A x (1 : V) 0, ⟨by
    intro p x
    change kernel P X A ((p : G) * x) (1 : V) 0 = kernel P X A x (1 : V) 0
    rw [kernel_left]
    rfl, by
    intro p x
    change kernel P X A (x * (p : G)) (1 : V) 0 = kernel P X A x (1 : V) 0
    rw [kernel_right]
    rfl⟩⟩

theorem kernel_scalar (A : End) (x : G) (v : V) :
    kernel P X A x v = (scalarKernel P A).val x • v := by
  have hv : v = v 0 • (1 : V) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  conv_lhs => rw [hv]
  rw [map_smul]
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi, scalarKernel, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem operator_scalarKernel (A : End) : operator P (scalarKernel P A) = A := by
  apply hom_ext_supportedUnit P X R
  intro v
  apply Subtype.ext
  funext x
  change kernel P X (operator P (scalarKernel P A)) x v = kernel P X A x v
  rw [kernel_operator, kernel_scalar]

theorem scalarKernel_operator (c : kernelSpace P) : scalarKernel P (operator P c) = c := by
  apply Subtype.ext
  funext x
  change kernel P X (operator P c) x (1 : V) 0 = c.val x
  rw [kernel_operator]
  simp

/-- Actual full carrier equivalence, with no support-basis or dimension input. -/
def coordinates : End ≃ₗ[ℂ] kernelSpace P where
  toFun := scalarKernel P
  invFun := operator P
  left_inv := operator_scalarKernel P
  right_inv := scalarKernel_operator P
  map_add' := by
    intro A B
    apply Subtype.ext
    funext x
    rfl
  map_smul' := by
    intro a A
    apply Subtype.ext
    funext x
    rfl

/-- The source's scalar support is exactly the existing coinduced support. -/
theorem operator_mem_support_iff (c : kernelSpace P) (n : G) :
    operator P c ∈ supportSpace P X n ↔
      ∀ x, (¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) → c.val x = 0 := by
  constructor
  · intro h x hx
    have hz := congrFun (h (1 : V) x hx) 0
    rw [kernel_operator] at hz
    simpa using hz
  · intro h v x hx
    rw [kernel_operator, h x hx, zero_smul]

end Feit.TrialityTrivialKernelCoordinatesR56
