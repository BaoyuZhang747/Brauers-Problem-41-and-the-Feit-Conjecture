import Feit.FiniteSchurSpanningR6
import Feit.PartitionShapeEquivalenceR3
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A genuine finite Schur basis and degree-wise transpose involution.
The literal Jacobi--Trudi vectors span by the proved triangularity argument.
Their number equals the dimension computed from the existing specialized
Hall--Littlewood basis, so they are linearly independent. In the stable range
d<=n, actual Young-diagram transposition permutes this derived basis.
No Schur basis or transpose-map premise is supplied. This module asserts
neither multiplicativity nor power-sum/Adams compatibility of the map. -/

noncomputable section
namespace Feit.FiniteSchurTransposeR6
open FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 PartitionShapeEquivalenceR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (R : Type*) [Field R] (n d : ℕ)

include h hb in
theorem finrank_eq_card_shapes :
    Module.finrank R (space R n d) = Fintype.card (Shapes n d) :=
  Module.finrank_eq_card_basis (SpecializedHallLittlewoodBasisR3.basis h hb
    ((Int.castRingHom R).comp (Polynomial.evalRingHom (0 : ℤ))) n d)

include h hb ht in
theorem schur_linearIndependent : LinearIndependent R (schurVector R n d) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [FiniteSchurSpanningR6.span_eq_top n d h hb ht
      ((Int.castRingHom R).comp (Polynomial.evalRingHom (0 : ℤ)))]
  · exact (finrank_eq_card_shapes h hb R n d).symm

def schurBasis : Module.Basis (Shapes n d) R (space R n d) :=
  Module.Basis.mk (schur_linearIndependent h hb ht R n d)
    (by rw [FiniteSchurSpanningR6.span_eq_top n d h hb ht
      ((Int.castRingHom R).comp (Polynomial.evalRingHom (0 : ℤ)))])

@[simp] theorem schurBasis_apply (mu : Shapes n d) :
    schurBasis h hb ht R n d mu = schurVector R n d mu :=
  Module.Basis.mk_apply _ _ mu

/-- Transpose the actual diagram and return its same-alphabet padded rows. -/
def transposeIndex (hdn : d ≤ n) (mu : Shapes n d) : Shapes n d :=
  (allEquiv n d hdn).symm (partitionTranspose (allEquiv n d hdn mu))

@[simp] theorem transposeIndex_involutive (hdn : d ≤ n) (mu : Shapes n d) :
    transposeIndex n d hdn (transposeIndex n d hdn mu) = mu := by
  simp only [transposeIndex, Equiv.apply_symm_apply, partitionTranspose_involutive,
    Equiv.symm_apply_apply]

@[simp] theorem transposeIndex_partition (hdn : d ≤ n)
    (lam : PartitionJordanStringsR3.PartitionOf d) :
    transposeIndex n d hdn ((allEquiv n d hdn).symm lam) =
      (allEquiv n d hdn).symm (partitionTranspose lam) := by
  simp only [transposeIndex, Equiv.apply_symm_apply]

def schurTranspose (hdn : d ≤ n) : space R n d →ₗ[R] space R n d :=
  (schurBasis h hb ht R n d).constr R
    (fun mu => schurVector R n d (transposeIndex n d hdn mu))

@[simp] theorem schurTranspose_schur (hdn : d ≤ n) (mu : Shapes n d) :
    schurTranspose h hb ht R n d hdn (schurVector R n d mu) =
      schurVector R n d (transposeIndex n d hdn mu) := by
  simpa only [schurTranspose, schurBasis_apply] using
    (schurBasis h hb ht R n d).constr_basis R
      (fun nu => schurVector R n d (transposeIndex n d hdn nu)) mu

theorem schurTranspose_partition (hdn : d ≤ n)
    (lam : PartitionJordanStringsR3.PartitionOf d) :
    schurTranspose h hb ht R n d hdn
        (schurVector R n d ((allEquiv n d hdn).symm lam)) =
      schurVector R n d ((allEquiv n d hdn).symm (partitionTranspose lam)) := by
  rw [schurTranspose_schur, transposeIndex_partition]

theorem schurTranspose_square (hdn : d ≤ n) :
    (schurTranspose h hb ht R n d hdn).comp (schurTranspose h hb ht R n d hdn) =
      LinearMap.id := by
  apply (schurBasis h hb ht R n d).ext
  intro mu
  simp only [schurBasis_apply, LinearMap.comp_apply, schurTranspose_schur,
    transposeIndex_involutive, LinearMap.id_apply]

theorem schurTranspose_involutive (hdn : d ≤ n) :
    Function.Involutive (schurTranspose h hb ht R n d hdn) := by
  intro p
  exact congrArg (fun f : space R n d →ₗ[R] space R n d => f p)
    (schurTranspose_square h hb ht R n d hdn)

end Feit.FiniteSchurTransposeR6
