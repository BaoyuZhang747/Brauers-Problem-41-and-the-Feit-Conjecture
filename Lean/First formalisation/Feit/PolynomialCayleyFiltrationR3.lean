import Feit.WeightedCayleyKawanakaIdentitiesR3
import Feit.MatrixFrobeniusCayleyR2

/-! The actual filtered Cayley bijection, with its two directions given by
the fixed coordinate polynomials already constructed in the 1054 baseline.
The same polynomials satisfy the K3 error and actual Frobenius covariance.
These are concrete matrix statements, not an assumed Kawanaka predicate or
a claim that the algebraic cocharacter groups have already been identified. -/

noncomputable section
namespace Feit.PolynomialCayleyFiltrationR3
open AllCharacteristicCayleyR2 WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2
open MatrixCayleyPolynomialsR2 MatrixFrobeniusCayleyR2
open scoped commutatorElement

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The literal Cayley map and inverse on the actual positive weighted groups. -/
def filteredEquiv (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    unitSubgroup K w a ha ≃ filtration K w a where
  toFun u := ⟨cayley δ ε u.val.val,
    cayley_mem_filtration δ ε hsum w a ha u.val.val u.property⟩
  invFun x := ⟨uncayleyUnit δ ε x.val
    (isNilpotent_of_positive_filtration w a ha x.val x.property), by
      change (uncayleyUnit δ ε x.val _ : Matrix n n K) - 1 ∈ filtration K w a
      rw [uncayleyUnit_val]
      exact uncayley_sub_one_mem_filtration δ ε hsum w a ha x.val x.property⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    change (uncayleyUnit δ ε (cayley δ ε u.val.val)
      (isNilpotent_of_positive_filtration w a ha _
        (cayley_mem_filtration δ ε hsum w a ha _ u.property)) : Matrix n n K) = u.val.val
    rw [uncayleyUnit_val, uncayley_cayley δ ε hsum _
      (isNilpotent_of_positive_filtration w a ha _ u.property)]
  right_inv x := by
    apply Subtype.ext
    change cayley δ ε (uncayleyUnit δ ε x.val
      (isNilpotent_of_positive_filtration w a ha _ x.property) : Matrix n n K) = x.val
    rw [uncayleyUnit_val, cayley_uncayley δ ε hsum _
      (isNilpotent_of_positive_filtration w a ha _ x.property)]

variable (δ ε : K) (hsum : δ + ε = 1) (w : n → ℤ) (a : ℤ) (ha : 0 < a)

@[simp] theorem filteredEquiv_val (u : unitSubgroup K w a ha) :
    (filteredEquiv δ ε hsum w a ha u).val = cayley δ ε u.val.val := rfl

@[simp] theorem filteredEquiv_symm_val (x : filtration K w a) :
    ((filteredEquiv δ ε hsum w a ha).symm x).val.val = uncayley δ ε x.val :=
  uncayleyUnit_val δ ε x.val (isNilpotent_of_positive_filtration w a ha _ x.property)

/-- A fixed polynomial matrix describes the forward bijection at every point. -/
theorem filteredEquiv_coordinate (u : unitSubgroup K w a ha) :
    (filteredEquiv δ ε hsum w a ha u).val =
      evaluate K n u.val.val (forwardPolynomial δ) :=
  (evaluate_forward δ ε hsum _
    (isNilpotent_of_positive_filtration w a ha _ u.property)).symm

/-- A fixed polynomial matrix also describes the inverse bijection. -/
theorem filteredEquiv_symm_coordinate (x : filtration K w a) :
    ((filteredEquiv δ ε hsum w a ha).symm x).val.val =
      evaluate K n x.val (reversePolynomial δ ε) := by
  rw [filteredEquiv_symm_val, evaluate_reverse δ ε _
    (isNilpotent_of_positive_filtration w a ha _ x.property)]

/-- The forward bijection preserves every higher filtration level. In particular
the level-two instance is the concrete matrix assertion in Taylor's K1. -/
theorem filteredEquiv_mem (b : ℤ) (hab : a ≤ b) (u : unitSubgroup K w a ha)
    (hu : u.val.val - 1 ∈ filtration K w b) :
    (filteredEquiv δ ε hsum w a ha u).val ∈ filtration K w b :=
  cayley_mem_filtration δ ε hsum w b (lt_of_lt_of_le ha hab) _ hu

include hsum ha in
/-- The actual coordinate polynomials satisfy Taylor's K3 with c_i=1. -/
theorem coordinate_commutator_error (u v : (Matrix n n K)ˣ)
    (hu : u.val - 1 ∈ filtration K w a) (hv : v.val - 1 ∈ filtration K w a) :
    evaluate K n (⁅u, v⁆).val (forwardPolynomial δ) -
      (evaluate K n u.val (forwardPolynomial δ) * evaluate K n v.val (forwardPolynomial δ) -
        evaluate K n v.val (forwardPolynomial δ) * evaluate K n u.val (forwardPolynomial δ)) ∈
      filtration K w (2 * a + 1) := by
  have hc := commutator_sub_one_mem w a a ha ha u v hu hv
  rw [evaluate_forward δ ε hsum _
      (isNilpotent_of_positive_filtration w (a + a) (by omega) _ hc),
    evaluate_forward δ ε hsum _ (isNilpotent_of_positive_filtration w a ha _ hu),
    evaluate_forward δ ε hsum _ (isNilpotent_of_positive_filtration w a ha _ hv)]
  exact WeightedCayleyKawanakaIdentitiesR3.commutator_error_next δ ε hsum w a ha u v hu hv

omit hsum ha in
/-- Frobenius covariance of the forward coordinate polynomials on the entire
unipotent locus. No claim of preservation of arbitrary weights is made. -/
theorem coordinate_forward_frobenius (σ : K →+* K) (htrace : δ + σ δ = 1)
    (hdelta : σ (σ δ) = δ) (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    evaluate K n (groupFrobenius σ u) (forwardPolynomial δ) =
      lieFrobenius σ (evaluate K n u (forwardPolynomial δ)) := by
  rw [evaluate_forward δ (σ δ) htrace _ (groupFrobenius_unipotent σ u hu),
    evaluate_forward δ (σ δ) htrace u hu]
  exact cayley_frobenius σ δ htrace hdelta u hu

omit hsum ha in
/-- The inverse coordinate polynomials satisfy the reverse Frobenius square. -/
theorem coordinate_reverse_frobenius (σ : K →+* K) (htrace : δ + σ δ = 1)
    (hdelta : σ (σ δ) = δ) (x : Matrix n n K) (hx : IsNilpotent x) :
    groupFrobenius σ (evaluate K n x (reversePolynomial δ (σ δ))) =
      evaluate K n (lieFrobenius σ x) (reversePolynomial δ (σ δ)) := by
  rw [evaluate_reverse δ (σ δ) x hx,
    evaluate_reverse δ (σ δ) _ (lieFrobenius_nilpotent σ x hx)]
  exact uncayley_frobenius σ δ htrace hdelta x hx

end Feit.PolynomialCayleyFiltrationR3
