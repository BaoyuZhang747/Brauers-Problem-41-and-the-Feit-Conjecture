import Feit.TypeA4PairQuarterSquareBIntersectionR23
import Feit.TypeA4PairTorusWeylQuotientR23

/-! The intersection of all actual matrixN conjugates of the original
constructed B is exactly its original matrix torus. The witness conjugate
is the actual inverse quarter-turn square. No Bruhat or Weyl-quotient
identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveBCoreR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairQuarterTurnUnitR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairQuarterSquareBIntersectionR23
open TypeA4PairTorusWeylSubgroupR23 TypeA4PairTorusWeylQuotientR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem matrixTorus_le_conjugate_positiveB (n : matrixN k) :
    matrixTorus k ≤ (positiveB k).map (MulAut.conj n.val) := by
  intro x hx
  have hn := matrixN_le_normalizer_matrixTorus k n.prop
  have hy : n.val⁻¹ * x * n.val ∈ matrixTorus k :=
    ((Subgroup.mem_normalizer_iff''.mp hn) x).mp hx
  refine ⟨n.val⁻¹ * x * n.val,
    (show matrixTorus k ≤ positiveB k from le_sup_left) hy, ?_⟩
  change n.val * (n.val⁻¹ * x * n.val) * n.val⁻¹ = x
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

theorem positiveB_core_matrixN :
    (⨅ n : matrixN k, (positiveB k).map (MulAut.conj n.val)) = matrixTorus k := by
  apply le_antisymm
  · intro x hx
    have hb : x ∈ positiveB k := by
      obtain ⟨y, hy, he⟩ := Subgroup.mem_iInf.mp hx (1 : matrixN k)
      change (1 : (Matrix Index Index k)ˣ) * y * 1⁻¹ = x at he
      have heq : y = x := by simpa only [inv_one, one_mul, mul_one] using he
      rwa [heq] at hy
    have hn : (quarterTurnUnit k ^ 2)⁻¹ ∈ matrixN k :=
      (matrixN k).inv_mem ((matrixN k).pow_mem (quarterTurnUnit_mem_matrixN k) 2)
    have hq : x ∈ (positiveB k).map (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) :=
      Subgroup.mem_iInf.mp hx ⟨(quarterTurnUnit k ^ 2)⁻¹, hn⟩
    have h : x ∈ positiveB k ⊓
        (positiveB k).map (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) := ⟨hb, hq⟩
    rwa [positiveB_inf_quarterSquare_conjugate] at h
  · exact le_iInf (matrixTorus_le_conjugate_positiveB k)

end Feit.TypeA4PairPositiveBCoreR23
