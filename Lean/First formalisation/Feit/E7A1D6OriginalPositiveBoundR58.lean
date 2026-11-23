import Feit.E7A1D6OriginalPositiveFamilyR58

/-! A bounded calculation in the SAME original seven E7 simple coordinates.
The retained natural A1 x D6 coordinates diagonalize the actual Cartan norm.
Even first coefficient, positive simple coefficients and norm two then bound
the SAME D4 quotient to zero or the five retained positive candidates.
No root enumeration, classification, reflection-word calculation or original
root/positive-system inhabitant is supplied. Those interpretations remain in
the original caller. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.E7A1D6OriginalPositiveBoundR58
open E7OrderSixLattice E7A1D6OriginalRelativeExclusionR57
  E7A1D6OriginalRelativeQuotientR58 E7A1D6OriginalNormalizerBlockR58
  E7A1D6OriginalPositiveFamilyR58

/-- The quadratic form of the retained original E7 Cartan matrix. -/
def cartanNorm (x : RationalSpace) : ℚ := ∑ i, x i * cartanPairing x i

/-- The exact Gram identity for the SAME natural coordinates, on every vector. -/
theorem gram_identity (x : RationalSpace) :
    2 * (hCoordinates x).1 ^ 2 + ∑ i, ((hCoordinates x).2 i) ^ 2 =
      cartanNorm x := by
  norm_num [cartanNorm, hCoordinates, cartanPairing, CartanMatrix.E₇,
    Fin.sum_univ_succ, Fin.succ, Fin.ofNat, Matrix.cons_val_zero',
    Matrix.cons_val_succ', Fin.ext_iff]
  try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  norm_num
  ring1!

private theorem integer_bound (a u v : ℤ)
    (ha : 0 ≤ a) (hpositive : a = 0 → 0 ≤ u ∧ 0 ≤ u + v)
    (hbound : 2 * a ^ 2 + u ^ 2 + v ^ 2 ≤ 2) :
    ((a : ℚ), ((u : ℚ), (v : ℚ))) = 0 ∨
      ((a : ℚ), ((u : ℚ), (v : ℚ))) ∈ positiveCandidates := by
  have ha1 : a ≤ 1 := by
    by_contra h
    have ha2 : 2 ≤ a := by omega
    nlinarith [sq_nonneg (a - 1), sq_nonneg u, sq_nonneg v]
  have hul : -1 ≤ u := by
    by_contra h
    have hu2 : u ≤ -2 := by omega
    nlinarith [sq_nonneg a, sq_nonneg (u + 1), sq_nonneg v]
  have huu : u ≤ 1 := by
    by_contra h
    have hu2 : 2 ≤ u := by omega
    nlinarith [sq_nonneg a, sq_nonneg (u - 1), sq_nonneg v]
  have hvl : -1 ≤ v := by
    by_contra h
    have hv2 : v ≤ -2 := by omega
    nlinarith [sq_nonneg a, sq_nonneg u, sq_nonneg (v + 1)]
  have hvu : v ≤ 1 := by
    by_contra h
    have hv2 : 2 ≤ v := by omega
    nlinarith [sq_nonneg a, sq_nonneg u, sq_nonneg (v - 1)]
  interval_cases a <;> interval_cases u <;> interval_cases v
  all_goals norm_num [positiveCandidates] at *

/-- The bound uses the original integer coordinates and retains the actual
root norm and positivity as structural interpretation, not a candidate bound. -/
theorem positive_bound (z : Lattice) (heven : (2 : ℤ) ∣ z 0)
    (hpositive : ∀ i, 0 ≤ z i)
    (hnorm : cartanNorm (integralEmbedding z) = 2) :
    coordinateMap (integralEmbedding z) = 0 ∨
      coordinateMap (integralEmbedding z) ∈ positiveCandidates := by
  obtain ⟨a, ha⟩ := heven
  have haQ : (z 0 : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
  have hhalf : (z 0 : ℚ) / 2 = (a : ℚ) := by rw [haQ]; ring
  have hgram := (gram_identity (integralEmbedding z)).trans hnorm
  have hnormZ : 2 * a ^ 2 + (z 6 - a) ^ 2 + (z 5 - z 6 - a) ^ 2 +
      (z 4 - z 5 - a) ^ 2 + (z 3 - z 4 - a) ^ 2 +
      (z 1 + z 2 - z 3 - a) ^ 2 + (z 2 - z 1 - a) ^ 2 = 2 := by
    norm_num [hCoordinates, integralEmbedding, rationalCoordinates,
      Fin.sum_univ_succ, hhalf] at hgram
    simp only [← add_assoc] at hgram
    exact_mod_cast hgram
  have ha0 : 0 ≤ a := by have hz := hpositive 0; omega
  have hp : a = 0 → 0 ≤ z 6 - a ∧ 0 ≤ (z 6 - a) + (z 5 - z 6 - a) := by
    intro h
    have h6 := hpositive 6
    have h5 := hpositive 5
    omega
  have hb : 2 * a ^ 2 + (z 6 - a) ^ 2 + (z 5 - z 6 - a) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (z 4 - z 5 - a), sq_nonneg (z 3 - z 4 - a),
      sq_nonneg (z 1 + z 2 - z 3 - a), sq_nonneg (z 2 - z 1 - a)]
  have hq : coordinateMap (integralEmbedding z) =
      ((a : ℚ), (((z 6 - a : ℤ) : ℚ), ((z 5 - z 6 - a : ℤ) : ℚ))) := by
    change ((z 0 : ℚ) / 2,
      ((z 6 : ℚ) - (z 0 : ℚ) / 2, (z 5 : ℚ) - (z 6 : ℚ) - (z 0 : ℚ) / 2)) = _
    simp only [hhalf, Int.cast_sub]
  rw [hq]
  exact integer_bound a (z 6 - a) (z 5 - z 6 - a) ha0 hp hb

end Feit.E7A1D6OriginalPositiveBoundR58
