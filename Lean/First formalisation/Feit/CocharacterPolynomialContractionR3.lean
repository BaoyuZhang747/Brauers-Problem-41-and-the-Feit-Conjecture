import Feit.CocharacterPolynomialFiltrationR3

/-! Actual polynomial contraction curves for the positive cocharacter group.
A matrix unit belongs to U1 exactly when its Laurent conjugation curve extends
to a polynomial matrix curve taking the identity at zero. The extension and
its inverse are constructed over K[X] itself, so the witness is an actual
invertible polynomial matrix, not only an invertible collection of K-points. -/

noncomputable section
namespace Feit.CocharacterPolynomialContractionR3
open CocharacterPolynomialFiltrationR3 WeightedUnipotentSubgroupsR2
open IntegerWeightCocharacterLaurentR3

variable (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℤ)

def polynomialInclusion : Matrix n n (Polynomial K) →+* Matrix n n (LaurentPolynomial K) :=
  Polynomial.toLaurent.mapMatrix

theorem polynomialInclusion_injective : Function.Injective (polynomialInclusion K (n := n)) := by
  intro P Q h
  apply Matrix.ext
  intro i j
  apply Polynomial.toLaurent_injective
  exact congrArg (fun M : Matrix n n (LaurentPolynomial K) => M i j) h

def polynomialEvaluation (t : K) : Matrix n n (Polynomial K) →+* Matrix n n K :=
  (Polynomial.evalRingHom t).mapMatrix

theorem orbit_one : orbit K w (1 : Matrix n n K) = 1 := by
  change (coordinates K w).val * LaurentPolynomial.C.mapMatrix 1 *
    ((coordinates K w)⁻¹).val = 1
  rw [map_one, mul_one, Units.mul_inv]

theorem orbit_sub (x y : Matrix n n K) :
    orbit K w (x - y) = orbit K w x - orbit K w y := by
  ext i j
  simp only [orbit_apply, Matrix.sub_apply, map_sub, sub_mul]

theorem orbit_mul (x y : Matrix n n K) :
    orbit K w (x * y) = orbit K w x * orbit K w y := by
  change (coordinates K w).val * LaurentPolynomial.C.mapMatrix (x * y) *
      ((coordinates K w)⁻¹).val =
    ((coordinates K w).val * LaurentPolynomial.C.mapMatrix x * ((coordinates K w)⁻¹).val) *
      ((coordinates K w).val * LaurentPolynomial.C.mapMatrix y * ((coordinates K w)⁻¹).val)
  rw [map_mul]
  symm
  calc
    _ = (coordinates K w).val * LaurentPolynomial.C.mapMatrix x *
        (((coordinates K w)⁻¹).val * (coordinates K w).val) *
          LaurentPolynomial.C.mapMatrix y * ((coordinates K w)⁻¹).val := by noncomm_ring
    _ = _ := by rw [Units.inv_mul, mul_one]; noncomm_ring

/-- Exact polynomial extension of the conjugation curve, with value one at zero. -/
theorem exists_polynomial_contraction_iff (u : (Matrix n n K)ˣ) :
    u ∈ unitSubgroup K w 1 (by decide) ↔
      ∃ P : Matrix n n (Polynomial K),
        polynomialInclusion K P = orbit K w u.val ∧ polynomialEvaluation K 0 P = 1 := by
  have hmem : u ∈ unitSubgroup K w 1 (by decide) ↔
      HasPolynomialOrder K w 1 (u.val - 1) :=
    mem_unitSubgroup_iff K w 1 (by decide) u
  rw [hmem, hasPolynomialOrder_iff_exists_matrix]
  constructor
  · rintro ⟨P, hdiv, hP⟩
    refine ⟨1 + P, ?_, ?_⟩
    · change polynomialInclusion K (1 + P) = _
      rw [map_add, map_one]
      change 1 + P.map Polynomial.toLaurent = _
      rw [hP, orbit_sub, orbit_one]
      abel
    · rw [map_add, map_one]
      suffices polynomialEvaluation K 0 P = 0 by rw [this, add_zero]
      ext i j
      have hd : Polynomial.X ∣ P i j := by simpa only [pow_one] using hdiv i j
      exact (Polynomial.coeff_zero_eq_eval_zero (P i j)).symm.trans
        (Polynomial.X_dvd_iff.mp hd)
  · rintro ⟨P, hP, hzero⟩
    refine ⟨P - 1, ?_, ?_⟩
    · intro i j
      rw [pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      have he : polynomialEvaluation K 0 (P - 1) = 0 := by rw [map_sub, hzero, map_one, sub_self]
      exact congrArg (fun M : Matrix n n K => M i j) he
    · change polynomialInclusion K (P - 1) = _
      rw [map_sub, map_one, hP, orbit_sub, orbit_one]

/-- The extension is unique as a polynomial matrix, even when K is finite. -/
theorem polynomial_contraction_unique (u : (Matrix n n K)ˣ)
    (P Q : Matrix n n (Polynomial K))
    (hP : polynomialInclusion K P = orbit K w u.val)
    (hQ : polynomialInclusion K Q = orbit K w u.val) : P = Q :=
  polynomialInclusion_injective K (hP.trans hQ.symm)

/-- Evaluation at each nonzero scalar recovers the genuine cocharacter orbit. -/
theorem polynomial_contraction_evaluation (u : (Matrix n n K)ˣ)
    (P : Matrix n n (Polynomial K))
    (hP : polynomialInclusion K P = orbit K w u.val) (t : Kˣ) :
    polynomialEvaluation K t.val P =
      (IntegerWeightCocharacterR3.cocharacter K w t).val * u.val *
        ((IntegerWeightCocharacterR3.cocharacter K w t)⁻¹).val := by
  have he := congrArg (fun M : Matrix n n (LaurentPolynomial K) =>
    M.map (LaurentPolynomial.eval₂ (RingHom.id K) t)) hP
  rw [evaluation_orbit] at he
  refine Eq.trans ?_ he
  ext i j
  exact (LaurentPolynomial.eval₂_toLaurent (RingHom.id K) t (P i j)).symm

/-- Both polynomial curves are mutually inverse over the polynomial ring itself. -/
theorem exists_polynomial_unit_contraction (u : unitSubgroup K w 1 (by decide)) :
    ∃ P : (Matrix n n (Polynomial K))ˣ,
      polynomialInclusion K P.val = orbit K w u.val.val ∧
      polynomialEvaluation K 0 P.val = 1 ∧
      ∀ t : Kˣ, polynomialEvaluation K t.val P.val =
        (IntegerWeightCocharacterR3.cocharacter K w t).val * u.val.val *
          ((IntegerWeightCocharacterR3.cocharacter K w t)⁻¹).val := by
  obtain ⟨P, hP, hPzero⟩ := (exists_polynomial_contraction_iff K w u.val).mp u.property
  obtain ⟨Q, hQ, hQzero⟩ := (exists_polynomial_contraction_iff K w u.val⁻¹).mp
    ((unitSubgroup K w 1 (by decide)).inv_mem u.property)
  have hPQ : P * Q = 1 := by
    apply polynomialInclusion_injective K
    rw [map_mul, map_one, hP, hQ, ← orbit_mul, Units.mul_inv, orbit_one]
  have hQP : Q * P = 1 := by
    apply polynomialInclusion_injective K
    rw [map_mul, map_one, hP, hQ, ← orbit_mul, Units.inv_mul, orbit_one]
  refine ⟨⟨P, Q, hPQ, hQP⟩, hP, hPzero, ?_⟩
  exact polynomial_contraction_evaluation K w u.val P hP

end Feit.CocharacterPolynomialContractionR3
