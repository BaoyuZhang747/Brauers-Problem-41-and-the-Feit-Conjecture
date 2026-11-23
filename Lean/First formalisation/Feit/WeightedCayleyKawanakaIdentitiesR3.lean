import Feit.WeightedCayleyFiltrationR2
import Feit.WeightedUnipotentLeadingTermsR2
import Feit.MatrixCayleyPolynomialsR2

/-! Concrete identities corresponding to Taylor Definition4.1, K2 and K3.
They hold for every positive integral filtration level, hence at levels1 and2,
with commutator coefficient exactly1. The map is the actual Cayley map and
its previously constructed fixed coordinate polynomials. Identification of
the weighted groups with algebraic U(lambda,i) remains a separate obligation;
no abstract predicate asserting a Kawanaka or Springer isomorphism is assumed. -/

noncomputable section
namespace Feit.WeightedCayleyKawanakaIdentitiesR3
open AllCharacteristicCayleyR2 WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2
open scoped commutatorElement

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (δ ε : K) (hsum : δ + ε = 1) (w : n → ℤ) (a : ℤ) (ha : 0 < a)

include hsum ha

theorem product_error (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    cayley δ ε (u * v).val - cayley δ ε u.val - cayley δ ε v.val ∈
      filtration K w (2 * a) := by
  have huv : (u * v).val - 1 ∈ filtration K w a := (unitSubgroup K w a ha).mul_mem hu hv
  have hprod : (u * v).val - 1 - ((u.val - 1) + (v.val - 1)) ∈ filtration K w (2 * a) := by
    simpa only [two_mul] using product_error_mem w a a u v hu hv
  have h := Submodule.sub_mem (filtration K w (2 * a))
    (Submodule.sub_mem (filtration K w (2 * a))
      (Submodule.add_mem (filtration K w (2 * a))
        (cayley_sub_mem_filtration δ ε hsum w a ha (u * v).val huv) hprod)
      (cayley_sub_mem_filtration δ ε hsum w a ha u.val hu))
    (cayley_sub_mem_filtration δ ε hsum w a ha v.val hv)
  convert h using 1 <;> abel

/-- The exact product error required at i=1,2, proved for every positive i. -/
theorem product_error_next (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    cayley δ ε (u * v).val - cayley δ ε u.val - cayley δ ε v.val ∈
      filtration K w (a + 1) :=
  filtration_antitone w (by omega) (product_error δ ε hsum w a ha u v hu hv)

theorem bracket_error (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    (cayley δ ε u.val * cayley δ ε v.val - cayley δ ε v.val * cayley δ ε u.val) -
      ((u.val - 1) * (v.val - 1) - (v.val - 1) * (u.val - 1)) ∈ filtration K w (3 * a) := by
  have hcu := cayley_mem_filtration δ ε hsum w a ha u.val hu
  have hcv := cayley_mem_filtration δ ε hsum w a ha v.val hv
  have hru := cayley_sub_mem_filtration δ ε hsum w a ha u.val hu
  have hrv := cayley_sub_mem_filtration δ ε hsum w a ha v.val hv
  have h1 : (cayley δ ε u.val - (u.val - 1)) * cayley δ ε v.val ∈ filtration K w (3 * a) := by
    convert mul_mem_filtration w (2 * a) a _ _ hru hcv using 1 <;> congr 1 <;> omega
  have h2 : (u.val - 1) * (cayley δ ε v.val - (v.val - 1)) ∈ filtration K w (3 * a) := by
    convert mul_mem_filtration w a (2 * a) _ _ hu hrv using 1 <;> congr 1 <;> omega
  have h3 : (cayley δ ε v.val - (v.val - 1)) * cayley δ ε u.val ∈ filtration K w (3 * a) := by
    convert mul_mem_filtration w (2 * a) a _ _ hrv hcu using 1 <;> congr 1 <;> omega
  have h4 : (v.val - 1) * (cayley δ ε u.val - (u.val - 1)) ∈ filtration K w (3 * a) := by
    convert mul_mem_filtration w a (2 * a) _ _ hv hru using 1 <;> congr 1 <;> omega
  have h := Submodule.sub_mem (filtration K w (3 * a))
    (Submodule.add_mem (filtration K w (3 * a)) h1 h2)
    (Submodule.add_mem (filtration K w (3 * a)) h3 h4)
  convert h using 1 <;> noncomm_ring

theorem commutator_error (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    cayley δ ε (⁅u, v⁆).val -
      (cayley δ ε u.val * cayley δ ε v.val - cayley δ ε v.val * cayley δ ε u.val) ∈
        filtration K w (3 * a) := by
  have hc : (⁅u, v⁆).val - 1 ∈ filtration K w (2 * a) := by
    simpa only [two_mul] using commutator_sub_one_mem w a a ha ha u v hu hv
  have hmap : cayley δ ε (⁅u, v⁆).val - ((⁅u, v⁆).val - 1) ∈ filtration K w (3 * a) :=
    filtration_antitone w (by omega : 3 * a ≤ 2 * (2 * a))
      (cayley_sub_mem_filtration δ ε hsum w (2 * a) (by omega) (⁅u, v⁆).val hc)
  have hgroup : (⁅u, v⁆).val - 1 -
      ((u.val - 1) * (v.val - 1) - (v.val - 1) * (u.val - 1)) ∈ filtration K w (3 * a) := by
    have h := commutator_error_mem w a a ha ha u v hu hv
    simpa only [min_self, show a + a + a = 3 * a by omega] using h
  have h := Submodule.sub_mem (filtration K w (3 * a))
    (Submodule.add_mem (filtration K w (3 * a)) hmap hgroup)
    (bracket_error δ ε hsum w a ha u v hu hv)
  convert h using 1 <;> abel

/-- Taylor's K3 error, with the fixed nonzero scalar c_i=1 in every characteristic. -/
theorem commutator_error_next (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    cayley δ ε (⁅u, v⁆).val -
      (cayley δ ε u.val * cayley δ ε v.val - cayley δ ε v.val * cayley δ ε u.val) ∈
        filtration K w (2 * a + 1) :=
  filtration_antitone w (by omega) (commutator_error δ ε hsum w a ha u v hu hv)

/-- The same K2 identity for the actual fixed coordinate polynomials. -/
theorem coordinate_product_error (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    MatrixCayleyPolynomialsR2.evaluate K n (u * v).val (MatrixCayleyPolynomialsR2.forwardPolynomial δ) -
      MatrixCayleyPolynomialsR2.evaluate K n u.val (MatrixCayleyPolynomialsR2.forwardPolynomial δ) -
      MatrixCayleyPolynomialsR2.evaluate K n v.val (MatrixCayleyPolynomialsR2.forwardPolynomial δ) ∈
        filtration K w (a + 1) := by
  have huv : (u * v).val - 1 ∈ filtration K w a := (unitSubgroup K w a ha).mul_mem hu hv
  rw [MatrixCayleyPolynomialsR2.evaluate_forward δ ε hsum _
      (isNilpotent_of_positive_filtration w a ha _ huv),
    MatrixCayleyPolynomialsR2.evaluate_forward δ ε hsum _
      (isNilpotent_of_positive_filtration w a ha _ hu),
    MatrixCayleyPolynomialsR2.evaluate_forward δ ε hsum _
      (isNilpotent_of_positive_filtration w a ha _ hv)]
  exact product_error_next δ ε hsum w a ha u v hu hv

end Feit.WeightedCayleyKawanakaIdentitiesR3
