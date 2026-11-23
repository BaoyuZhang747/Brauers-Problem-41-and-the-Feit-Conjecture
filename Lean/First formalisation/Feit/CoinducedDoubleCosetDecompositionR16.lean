import Feit.CoinducedSupportedExtensionR16

/-! Decompose an actual finite-index coinduced endomorphism by its genuine
subgroup double cosets. Each summand is constructed by restricting its kernel,
then extending the resulting subgroup intertwiner. No spanning premise. -/
noncomputable section
namespace Feit.CoinducedDoubleCosetDecompositionR16
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedSupportedExtensionR16
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] (P : Subgroup G)

def doubleSetoid : Setoid G where
  r x y := ∃ p : P, ∃ q : P, x = (p : G) * y * (q : G)
  iseqv := ⟨fun x => ⟨1, 1, by simp⟩,
    fun h => by
      obtain ⟨p, q, h⟩ := h
      exact ⟨p⁻¹, q⁻¹, by simp [h, mul_assoc]⟩,
    fun hxy hyz => by
      obtain ⟨p, q, hpq⟩ := hxy
      obtain ⟨r, s, hrs⟩ := hyz
      exact ⟨p * r, s * q, by simp [hpq, hrs, mul_assoc]⟩⟩

def Cell := Quotient (doubleSetoid P)

def cellOf (x : G) : Cell P := Quotient.mk (doubleSetoid P) x

theorem cell_eq_iff (x n : G) : cellOf P x = cellOf P n ↔
    ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G) := Quotient.eq

@[simp] theorem cellOf_left (p : P) (x : G) :
    cellOf P ((p : G) * x) = cellOf P x :=
  Quotient.sound ⟨p, 1, by simp⟩

@[simp] theorem cellOf_right (x : G) (p : P) :
    cellOf P (x * (p : G)) = cellOf P x :=
  Quotient.sound ⟨1, p, by simp⟩

variable (X : Representation K P V)

def restrictedKernel (c : Cell P)
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) :
    IntertwiningMap X ((coind P.subtype X).comp P.subtype) := by
  classical
  refine ⟨{
    toFun := fun v => ⟨fun x => if cellOf P x = c then kernel P X A x v else 0, ?_⟩
    map_add' := ?_
    map_smul' := ?_ }, ?_⟩
  · intro p x
    change (if cellOf P ((p : G) * x) = c then kernel P X A ((p : G) * x) v else 0) =
      X p (if cellOf P x = c then kernel P X A x v else 0)
    rw [cellOf_left, kernel_left]
    split <;> simp_all
  · intro v w
    apply Subtype.ext
    funext x
    change (if cellOf P x = c then kernel P X A x (v + w) else 0) =
      (if cellOf P x = c then kernel P X A x v else 0) +
      (if cellOf P x = c then kernel P X A x w else 0)
    split <;> simp_all
  · intro a v
    apply Subtype.ext
    funext x
    change (if cellOf P x = c then kernel P X A x (a • v) else 0) =
      a • (if cellOf P x = c then kernel P X A x v else 0)
    split <;> simp_all
  · intro p
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change (if cellOf P x = c then kernel P X A x (X p v) else 0) =
      (if cellOf P (x * (p : G)) = c then kernel P X A (x * (p : G)) v else 0)
    rw [cellOf_right, kernel_right]

variable [P.FiniteIndex]

def component (c : Cell P)
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) :
    IntertwiningMap (coind P.subtype X) (coind P.subtype X) :=
  extend P X (coind P.subtype X) (restrictedKernel P X c A)

theorem component_kernel (c : Cell P)
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) (x : G) (v : V) :
    kernel P X (component P X c A) x v =
      if cellOf P x = c then kernel P X A x v else 0 := by
  classical
  exact congrArg (fun f : coindV P.subtype X => f.val x)
    (extend_supportedUnit P X (coind P.subtype X) (restrictedKernel P X c A) v)

theorem component_support (n : G)
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (x : G) (v : V)
    (hx : ¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) :
    kernel P X (component P X (cellOf P n) A) x v = 0 := by
  classical
  rw [component_kernel, if_neg (fun h => hx ((cell_eq_iff P x n).mp h))]

noncomputable instance cellFintype [Finite G] : Fintype (Cell P) :=
  Fintype.ofFinite (Quotient (doubleSetoid P))

theorem sum_components [Finite G]
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) :
    ∑ c : Cell P, component P X c A = A := by
  classical
  apply hom_ext_supportedUnit P X (coind P.subtype X)
  intro v
  apply Subtype.ext
  funext x
  simp only [IntertwiningMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  change (∑ c : Cell P, kernel P X (component P X c A) x v) = kernel P X A x v
  simp only [component_kernel]
  simp

end Feit.CoinducedDoubleCosetDecompositionR16
