import Feit.TypeA4PairCoefficientGaloisOuterR23

/-! Exact outer orders from the actual faithful coefficient action. The
relative Frobenius image has the actual extension degree. The SAME corrected
outer image has the prime-field degree without a primitive fifth root or a
residue-order condition. This does not remove the correcting-word condition
from the order of the corrected automorphism itself, and does not identify
the matrix group with the original Carter group. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCoefficientOuterOrderR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedFrobeniusR21 TypeA4PairCoefficientGaloisOuterR23

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem galois_frobenius_order (K : Type*) [Field K] [Algebra K k]
    [Fintype K] [Finite k] :
    orderOf (galoisOuter k K (FiniteField.frobeniusAlgEquivOfAlgebraic K k)) =
      Module.finrank K k := by
  rw [orderOf_injective (galoisOuter k K) (galoisOuter_injective k K)]
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K k

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem corrected_outer_order_eq_frobenius (n : ℕ) :
    orderOf (outerAutomorphismMap (rootGenerated k) (correctedRootFrobenius k p n)) =
      orderOf (frobeniusEquiv k p) := by
  rw [corrected_outer_eq_coefficient]
  exact orderOf_injective (coefficientOuter k) (coefficientOuter_injective k) _

theorem corrected_outer_order_eq_degree [Finite k] (n f : ℕ)
    (hcard : Nat.card k = p ^ f) :
    orderOf (outerAutomorphismMap (rootGenerated k) (correctedRootFrobenius k p n)) =
      f := by
  have hpc : p.Prime ∧ CharP k p := by
    cases (inferInstance : ExpChar k p) with
    | zero => exact False.elim ((CharP.char_ne_zero_of_finite k 0) rfl)
    | prime hprime => exact ⟨hprime, inferInstance⟩
  letI : Fact p.Prime := ⟨hpc.1⟩
  letI : CharP k p := hpc.2
  letI : Fintype k := Fintype.ofFinite k
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hd : Module.finrank (ZMod p) k = f := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    calc
      p ^ Module.finrank (ZMod p) k = Fintype.card k := by
        simpa only [ZMod.card] using
          (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
      _ = p ^ f := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hfr : galoisOuter k (ZMod p)
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) =
      outerAutomorphismMap (rootGenerated k) (correctedRootFrobenius k p n) := by
    rw [corrected_outer_eq_coefficient]
    change coefficientOuter k
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k).toRingEquiv =
      coefficientOuter k (frobeniusEquiv k p)
    congr 1
    ext x
    change x ^ Fintype.card (ZMod p) = x ^ p
    rw [ZMod.card]
  rw [← hfr, galois_frobenius_order, hd]

end Feit.TypeA4PairCoefficientOuterOrderR23
