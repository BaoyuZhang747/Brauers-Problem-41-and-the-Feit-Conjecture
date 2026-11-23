import Mathlib.FieldTheory.Finite.Trace

/-! An actual trace-one coefficient in a quadratic finite-field extension,
as used in `uniform_staircases.tex`. Trace surjectivity follows from
separability, and the trace is proved to be x+x^q. No division by two is
used. The Frobenius involution is asserted only on the quadratic field. -/

noncomputable section
namespace Feit.QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

include hquad

omit [Finite F] in
/-- The stated dimension supplies finite dimensionality; it is not a separate premise. -/
theorem finiteDimensional : FiniteDimensional F K :=
  Module.finite_of_finrank_pos (hquad ▸ (by decide : 0 < 2))

omit [Finite F] in
theorem card_eq : Nat.card K = Nat.card F ^ 2 := by
  let : FiniteDimensional F K := finiteDimensional F K hquad
  rw [Module.natCard_eq_pow_finrank (K := F), hquad]

theorem finite_extension : Finite K := by
  apply Nat.finite_of_card_ne_zero
  rw [card_eq F K hquad]
  exact pow_ne_zero 2 Nat.card_pos.ne'

/-- In degree two the actual field trace is precisely the Frobenius sum. -/
theorem trace_formula (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + x ^ Nat.card F := by
  let : Finite K := finite_extension F K hquad
  rw [FiniteField.algebraMap_trace_eq_sum_pow F K x, hquad]
  simp [Finset.sum_range_succ]

/-- Separability of finite fields makes the trace onto, including in characteristic two. -/
theorem exists_trace_one : ∃ δ : K, Algebra.trace F K δ = 1 := by
  let : FiniteDimensional F K := finiteDimensional F K hquad
  exact Algebra.trace_surjective F K 1

/-- A constructed coefficient for the source Cayley map. -/
def delta : K := (exists_trace_one F K hquad).choose

theorem delta_trace : Algebra.trace F K (delta F K hquad) = 1 :=
  (exists_trace_one F K hquad).choose_spec

theorem delta_add_pow_card : delta F K hquad + (delta F K hquad) ^ Nat.card F = 1 := by
  rw [← trace_formula F K hquad, delta_trace, map_one]

/-- The quadratic field has q squared elements, so its q-squared power map is identity. -/
theorem pow_card_sq (x : K) : x ^ (Nat.card F ^ 2) = x := by
  let : Finite K := finite_extension F K hquad
  let : Fintype K := Fintype.ofFinite K
  rw [← card_eq F K hquad, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

theorem pow_card_twice (x : K) : (x ^ Nat.card F) ^ Nat.card F = x := by
  rw [← pow_mul, ← pow_two]
  exact pow_card_sq F K hquad x

/-- The genuine F-algebra Frobenius automorphism of the quadratic field. -/
def sigma : K ≃ₐ[F] K := by
  let : Fintype F := Fintype.ofFinite F
  let : FiniteDimensional F K := finiteDimensional F K hquad
  exact FiniteField.frobeniusAlgEquivOfAlgebraic F K

@[simp] theorem sigma_apply (x : K) : sigma F K hquad x = x ^ Nat.card F := by
  let : Fintype F := Fintype.ofFinite F
  simp only [sigma, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

theorem sigma_involutive : Function.Involutive (sigma F K hquad) := by
  intro x
  rw [sigma_apply, sigma_apply]
  exact pow_card_twice F K hquad x

theorem delta_add_sigma : delta F K hquad + sigma F K hquad (delta F K hquad) = 1 := by
  rw [sigma_apply]
  exact delta_add_pow_card F K hquad

theorem sigma_delta_add_delta : sigma F K hquad (delta F K hquad) + delta F K hquad = 1 := by
  rw [add_comm]
  exact delta_add_sigma F K hquad

end Feit.QuadraticFiniteFieldTraceOneR2
