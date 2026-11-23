import Feit.TrialityTrivialKernelCoordinatesR56

/-! Literal right-coset sum for the same constructed trivial-source operator.
The exact action R(g)f(x)=f(x*g) fixes the convolution order. No multiplication
equivalence is assumed; the product formula follows from the existing actual
finite-index induction/coinduction map. Original Weyl, normalized basis and
triality algebraic-group identifications remain separate source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialKernelCosetProductR56
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedSupportedExtensionR16 TrialityTrivialKernelCoordinatesR56
open scoped BigOperators
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {G : Type*} [Group G] (P : Subgroup G) [P.FiniteIndex]
local notation "V" => Fin 1 → ℂ
local notation "X" => Representation.trivial ℂ P V
local notation "R" => coind P.subtype X

/-- Explicit coset formula with the same right-action convention. -/
theorem operator_apply_cosets (c : kernelSpace P) (f : coindV P.subtype X) (x : G) :
    (operator P c f).val x =
      ∑ z : Quotient (QuotientGroup.rightRel P),
        c.val (x * z.out⁻¹) • f.val z.out := by
  classical
  change (inductionMap P X R (inducingMap P c)
    (Rep.coindToInd (Rep.of X) f)).val x = _
  rw [Rep.coindToInd_apply]
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  conv_lhs => rw [← Quotient.out_eq z]
  rw [Quotient.liftOn_mk, inductionMap_mk]
  rfl

/-- The product uses c(x*g^-1)*d(g), with no reversed-word ambiguity hidden
in an abstract algebra isomorphism. -/
theorem scalarKernel_comp (c d : kernelSpace P) (x : G) :
    (scalarKernel P ((operator P c).comp (operator P d))).val x =
      ∑ z : Quotient (QuotientGroup.rightRel P),
        c.val (x * z.out⁻¹) * d.val z.out := by
  classical
  change (operator P c (operator P d (supportedUnit P X (1 : V)))).val x 0 = _
  rw [operator_apply_cosets]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  change (c.val (x * z.out⁻¹) • kernel P X (operator P d) z.out (1 : V)) 0 = _
  rw [kernel_operator]
  simp [Pi.smul_apply, smul_eq_mul]

end Feit.TrialityTrivialKernelCosetProductR56
