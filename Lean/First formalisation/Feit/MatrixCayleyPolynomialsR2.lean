import Feit.CayleyPolynomialDenominatorsR2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-! Uniform coordinate polynomials for the all-characteristic Cayley maps.

The nilpotence exponent is derived from the matrix size by Cayley--Hamilton.
Consequently the same matrices of multivariate polynomials represent the maps
at every point of the nilpotent and unipotent loci, including characteristic two.
This is the explicit polynomial content of `uniform_staircases.tex:69--71`;
no variety or scheme interface is assumed here. -/

noncomputable section
namespace Feit.MatrixCayleyPolynomialsR2

open AllCharacteristicCayleyR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The dimension is a uniform nilpotence exponent, derived from actual
nilpotence rather than supplied as a separate hypothesis. -/
theorem nilpotent_pow_card (x : Matrix n n K) (hx : IsNilpotent x) :
    x ^ Fintype.card n = 0 := by
  have hchar : x.charpoly = Polynomial.X ^ Fintype.card n :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx).eq_zero
  simpa only [hchar, map_pow, Polynomial.aeval_X] using x.aeval_self_charpoly

theorem nilpotent_iff_pow_card (x : Matrix n n K) :
    IsNilpotent x ↔ x ^ Fintype.card n = 0 :=
  ⟨nilpotent_pow_card x, fun h => ⟨Fintype.card n, h⟩⟩

variable (K n)

/-- Evaluation of coordinate polynomials at the actual entries of a matrix. -/
def evaluate (x : Matrix n n K) :
    Matrix n n (MvPolynomial (n × n) K) →ₐ[K] Matrix n n K :=
  (MvPolynomial.aeval fun p : n × n => x p.1 p.2).mapMatrix

@[simp] theorem evaluate_variables (x : Matrix n n K) :
    evaluate K n x (Matrix.mvPolynomialX n n K) = x :=
  Matrix.mvPolynomialX_mapMatrix_aeval K x

variable {K n}

/-- One fixed polynomial matrix for the inverse of the forward denominator. -/
def forwardDenominatorPolynomial (δ : K) : Matrix n n (MvPolynomial (n × n) K) :=
  ∑ i ∈ Finset.range (Fintype.card n),
    ((-δ) • (Matrix.mvPolynomialX n n K - 1)) ^ i

/-- One fixed polynomial matrix for the inverse of the reverse denominator. -/
def reverseDenominatorPolynomial (δ : K) : Matrix n n (MvPolynomial (n × n) K) :=
  ∑ i ∈ Finset.range (Fintype.card n), (δ • Matrix.mvPolynomialX n n K) ^ i

/-- The actual coordinate polynomials of the forward Cayley map. -/
def forwardPolynomial (δ : K) : Matrix n n (MvPolynomial (n × n) K) :=
  (Matrix.mvPolynomialX n n K - 1) * forwardDenominatorPolynomial δ

/-- The actual coordinate polynomials of the reverse Cayley map. -/
def reversePolynomial (δ ε : K) : Matrix n n (MvPolynomial (n × n) K) :=
  (1 + ε • Matrix.mvPolynomialX n n K) * reverseDenominatorPolynomial δ

theorem evaluate_forward_denominator (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    evaluate K n u (forwardDenominatorPolynomial δ) =
      Ring.inverse (δ • u + ε • (1 : Matrix n n K)) := by
  rw [cayley_denominator_inverse_eq_sum δ ε hsum u (Fintype.card n)
    (nilpotent_pow_card (u - 1) hu)]
  simp only [forwardDenominatorPolynomial, map_sum, map_pow, map_smul,
    map_sub, map_one, evaluate_variables]

theorem evaluate_reverse_denominator (δ : K) (x : Matrix n n K)
    (hx : IsNilpotent x) :
    evaluate K n x (reverseDenominatorPolynomial δ) = Ring.inverse (1 - δ • x) := by
  rw [uncayley_denominator_inverse_eq_sum δ x (Fintype.card n) (nilpotent_pow_card x hx)]
  simp only [reverseDenominatorPolynomial, map_sum, map_pow, map_smul, evaluate_variables]

/-- The forward map is given on the entire unipotent locus by these fixed
multivariate coordinate polynomials. -/
theorem evaluate_forward (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    evaluate K n u (forwardPolynomial δ) = cayley δ ε u := by
  simp only [forwardPolynomial, map_mul, map_sub, map_one, evaluate_variables,
    evaluate_forward_denominator δ ε hsum u hu, cayley]

/-- The inverse map is given on the entire nilpotent locus by these fixed
multivariate coordinate polynomials. -/
theorem evaluate_reverse (δ ε : K) (x : Matrix n n K) (hx : IsNilpotent x) :
    evaluate K n x (reversePolynomial δ ε) = uncayley δ ε x := by
  simp only [reversePolynomial, map_mul, map_add, map_one, map_smul, evaluate_variables,
    evaluate_reverse_denominator δ x hx, uncayley]

theorem evaluate_forward_reverse (δ ε : K) (hsum : δ + ε = 1)
    (x : Matrix n n K) (hx : IsNilpotent x) :
    evaluate K n (evaluate K n x (reversePolynomial δ ε)) (forwardPolynomial δ) = x := by
  rw [evaluate_reverse δ ε x hx,
    evaluate_forward δ ε hsum _ (uncayley_unipotent δ ε hsum x hx),
    cayley_uncayley δ ε hsum x hx]

theorem evaluate_reverse_forward (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    evaluate K n (evaluate K n u (forwardPolynomial δ)) (reversePolynomial δ ε) = u := by
  rw [evaluate_forward δ ε hsum u hu,
    evaluate_reverse δ ε _ (cayley_nilpotent δ ε hsum u hu),
    uncayley_cayley δ ε hsum u hu]

end Feit.MatrixCayleyPolynomialsR2
