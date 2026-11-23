import Feit.TypeA4PairRootGeneratedCoefficientsR21
import Feit.TypeA4PairCorrectedMatrixFrobeniusR21
import Feit.TypeA4PairTorusGenerationR21

/-! The corrected coefficient Frobenius is an automorphism of the SAME
root-generated matrix subgroup. Its conjugating word and original order-five
point are actual elements of that subgroup, with membership derived from
the literal root factors and torus generation. No finite-E8 identification
or assumed normalizer, invariant subgroup or point membership is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairTorusGenerationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairCorrectedMatrixFrobeniusR21
open TypeA4PairOrderFiveMatrixPointR21 TypeA4PairMatrixFrobeniusR21

attribute [local instance] rootFintype

section CommRing
variable (k : Type*) [CommRing k]

theorem simpleUnit_mem (i : Fin 8) : simpleUnit k i ∈ rootGenerated k := by
  rw [← rankOneUnit_one]
  exact rankOneUnit_mem k i 1

theorem wordUnit_mem (w : List (Fin 8)) : wordUnit k w ∈ rootGenerated k := by
  induction w with
  | nil => exact (rootGenerated k).one_mem
  | cons i w ih =>
      rw [wordUnit_cons]
      exact (rootGenerated k).mul_mem ih (simpleUnit_mem k i)

theorem quarterTurnUnit_mem : quarterTurnUnit k ∈ rootGenerated k :=
  wordUnit_mem k _

theorem positiveLiftUnit_mem : positiveLiftUnit k ∈ rootGenerated k :=
  (rootGenerated k).mul_mem (quarterTurnUnit_mem k) (wordUnit_mem k _)

def positiveLiftInRootGroup : rootGenerated k :=
  ⟨positiveLiftUnit k, positiveLiftUnit_mem k⟩

theorem positiveLiftInRootGroup_val :
    (positiveLiftInRootGroup k : (Matrix Index Index k)ˣ) = positiveLiftUnit k := rfl

end CommRing

variable (k : Type*) [Field k]

def matrixPointInRootGroup {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) : rootGenerated k :=
  ⟨matrixPoint hζ, torusUnit_mem k _⟩

theorem matrixPointInRootGroup_val {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) :
    (matrixPointInRootGroup k hζ : (Matrix Index Index k)ˣ) = matrixPoint hζ := rfl

theorem matrixPointInRootGroup_order {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) :
    orderOf (matrixPointInRootGroup k hζ) = 5 := by
  have h := orderOf_injective (rootGenerated k).subtype Subtype.val_injective
    (matrixPointInRootGroup k hζ)
  exact h.symm.trans (matrixPoint_order hζ)

theorem coefficientAut_positiveLift (σ : k ≃+* k) :
    coefficientAut k σ (positiveLiftInRootGroup k) = positiveLiftInRootGroup k := by
  apply Subtype.ext
  exact coefficients_positiveLiftUnit k σ

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

def correctedRootFrobenius (n : ℕ) : MulAut (rootGenerated k) :=
  (coefficientAut k (iterateFrobeniusEquiv k p 1)).trans
    (MulAut.conj (positiveLiftInRootGroup k ^ n)⁻¹)

theorem correctedRootFrobenius_val (n : ℕ) (u : rootGenerated k) :
    (correctedRootFrobenius k p n u : (Matrix Index Index k)ˣ) =
      correctedFrobenius k p n u := by
  rw [correctedFrobenius_apply]
  simp only [correctedRootFrobenius, MulEquiv.trans_apply, MulAut.conj_apply,
    inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
    coefficientAut_val, positiveLiftInRootGroup_val]

theorem exists_correctedRootFrobenius_fixed {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)
    (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      coefficientAut k (iterateFrobeniusEquiv k p 1) (positiveLiftInRootGroup k ^ n) =
        positiveLiftInRootGroup k ^ n ∧
      correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
        matrixPointInRootGroup k hζ := by
  obtain ⟨n, hn, hcoeff, hfixed⟩ := exists_correctedFrobenius_fixed k p hζ hp
  refine ⟨n, hn, ?_, ?_⟩
  · apply Subtype.ext
    simpa only [coefficientAut_val, Subgroup.coe_pow, positiveLiftInRootGroup_val] using hcoeff
  · apply Subtype.ext
    rw [correctedRootFrobenius_val, matrixPointInRootGroup_val]
    exact hfixed

end Feit.TypeA4PairRootGeneratedFrobeniusR21
