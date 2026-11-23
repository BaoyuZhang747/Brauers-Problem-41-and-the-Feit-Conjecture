import Feit.TrialityTrivialKernelCoordinatesR56
import Feit.CoinducedDoubleCosetDecompositionR16

/-! The literal trivial-source operator on one actual double coset.
The one-dimensional support is proved using retained kernel evaluation;
no support-line or full-basis hypothesis is supplied. The identification of
these cells with the original triality Weyl/Tits data remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialKernelSupportLineR56
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open TrialityTrivialKernelCoordinatesR56 CoinducedDoubleCosetDecompositionR16
open CarterCoefficientSupportSpaceR16
attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] (P : Subgroup G) [P.FiniteIndex]
local notation "V" => Fin 1 → ℂ
local notation "X" => Representation.trivial ℂ P V
local notation "R" => coind P.subtype X
local notation "End" => IntertwiningMap R R

def deltaKernel (n : G) : kernelSpace P :=
  ⟨fun x => if cellOf P x = cellOf P n then 1 else 0,
    ⟨by intro p x; simp only [cellOf_left],
     by intro p x; simp only [cellOf_right]⟩⟩

def deltaOperator (n : G) : End := operator P (deltaKernel P n)

theorem kernel_delta (n x : G) (v : V) :
    kernel P X (deltaOperator P n) x v =
      (if cellOf P x = cellOf P n then (1 : ℂ) else 0) • v := by
  exact kernel_operator P (deltaKernel P n) x v

theorem delta_mem (n : G) : deltaOperator P n ∈ supportSpace P X n := by
  intro v x hx
  rw [kernel_delta, if_neg (fun h => hx ((cell_eq_iff P x n).mp h)), zero_smul]

theorem delta_ne_zero (n : G) : deltaOperator P n ≠ 0 := by
  intro hz
  have h := congrArg (fun A : End => kernel P X A n (1 : V) 0) hz
  rw [kernel_delta] at h
  change ((if cellOf P n = cellOf P n then (1 : ℂ) else 0) • (1 : V)) 0 = 0 at h
  have hbad : (1 : ℂ) = 0 := by simpa using h
  exact one_ne_zero hbad

/-- Every operator on this actual double coset is the indicated scalar multiple
of the constructed operator; the scalar is its same kernel value at n. -/
theorem support_line (n : G) (A : End) (hA : A ∈ supportSpace P X n) :
    A = (scalarKernel P A).val n • deltaOperator P n := by
  apply hom_ext_of_doubleCoset P X n A _ hA
    ((supportSpace P X n).smul_mem _ (delta_mem P n))
  apply LinearMap.ext
  intro v
  change kernel P X A n v = (scalarKernel P A).val n • kernel P X (deltaOperator P n) n v
  rw [kernel_scalar, kernel_delta]
  simp

end Feit.TrialityTrivialKernelSupportLineR56
