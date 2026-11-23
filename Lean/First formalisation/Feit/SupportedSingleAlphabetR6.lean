import Feit.MultialphabetSingleCoordinatesR6
import Feit.FinitePrimaryBasisIndicesR3
import Feit.PartitionShapeLabelsR3

/-! A supported degree-one alphabet carries the entire actual degree.
The finite local shape and homogeneous vector transports below retain their
literal polynomial/Young-diagram values. No support or coefficient equality
is added as mathematical input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SupportedSingleAlphabetR6
open MultialphabetHallLittlewoodBasisR3 MultialphabetSupportProjectionR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open PartitionJordanStringsR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (n N : ℕ) (i : Index w n N) (o₀ : O)
  (ho₀ : w o₀ = 1) (hi : supportedPattern w N {o₀} i.1)

include ho₀ hi in
theorem selected_degree : (i.1.val o₀).val = N := by
  have ht := i.1.property
  have he : (∑ o, w o * (i.1.val o).val) = (i.1.val o₀).val := by
    rw [Finset.sum_eq_single o₀]
    · rw [ho₀, one_mul]
    · intro o _ hne
      rw [hi o (by simpa only [Finset.mem_singleton] using hne), mul_zero]
    · simp
  exact he.symm.trans ht

def selectedPartition : PartitionOf N :=
  ⟨diagram (i.2 o₀), (diagram_card (i.2 o₀)).trans
    (selected_degree w n N i o₀ ho₀ hi)⟩

@[simp] theorem selectedPartition_val :
    (selectedPartition w n N i o₀ ho₀ hi).val = diagram (i.2 o₀) := rfl

section Transport
variable {R : Type*} [CommRing R] {a b : ℕ}

def castSpace (e : a = b) (p : space R n a) : space R n b := e ▸ p

@[simp] theorem castSpace_val (e : a = b) (p : space R n a) :
    (castSpace n e p).val = p.val := by cases e; rfl

def castShape (e : a = b) (mu : Shapes n a) : Shapes n b := e ▸ mu

@[simp] theorem castShape_diagram (e : a = b) (mu : Shapes n a) :
    diagram (castShape n e mu) = diagram mu := by cases e; rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (f : HallLittlewoodFractionR3.Coeff →+* R)

theorem coefficients_cast (e : a = b) (p : space R n a) (mu : Shapes n b) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f (castSpace n e p) mu =
      SpecializedHallLittlewoodBasisR3.coefficients h hb f p (castShape n e.symm mu) := by
  cases e
  rfl

end Transport

theorem selectedShape_eq (hN : N ≤ n) :
    castShape n (selected_degree w n N i o₀ ho₀ hi) (i.2 o₀) =
      (allEquiv n N hN).symm (selectedPartition w n N i o₀ ho₀ hi) := by
  apply (allEquiv n N hN).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact castShape_diagram n _ _

def localSchurVector (hN : N ≤ n) (lam : PartitionOf N) :
    space ℚ n (i.1.val o₀).val :=
  castSpace n (selected_degree w n N i o₀ ho₀ hi).symm
    (FiniteSchurHomogeneityR3.schurVector ℚ n N ((allEquiv n N hN).symm lam))

@[simp] theorem localSchurVector_val (hN : N ≤ n) (lam : PartitionOf N) :
    (localSchurVector w n N i o₀ ho₀ hi hN lam).val =
      FiniteJacobiTrudiR3.schur (Fin n) ℚ lam.val := by
  rw [localSchurVector, castSpace_val, PartitionShapeLabelsR3.schurVector_eq]
  exact congrArg (FiniteJacobiTrudiR3.schur (Fin n) ℚ)
    (congrArg Subtype.val ((allEquiv n N hN).apply_symm_apply lam))

theorem localSchurVector_coefficient
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (f : HallLittlewoodFractionR3.Coeff →+* ℚ) (hN : N ≤ n) (lam : PartitionOf N) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (localSchurVector w n N i o₀ ho₀ hi hN lam) (i.2 o₀) =
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector ℚ n N ((allEquiv n N hN).symm lam))
      ((allEquiv n N hN).symm (selectedPartition w n N i o₀ ho₀ hi)) := by
  rw [localSchurVector, coefficients_cast, selectedShape_eq]

end Feit.SupportedSingleAlphabetR6
