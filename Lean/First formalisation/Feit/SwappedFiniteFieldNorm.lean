import Feit.LangNormCarrier
import Mathlib.FieldTheory.Finite.Trace

/-!
The explicit two-coordinate torus norm in the even-field case of
`odd_type_b_quasiisolated.tex:287–293`. Its p-swapping action sends
(x,y) to (y^p,x^p). Actual finite-field norm surjectivity supplies the
required element (x,1); no torus-norm surjectivity premise is assumed.
The embedding of this concrete torus into a Lie group remains separate.
-/

noncomputable section
namespace Feit.SwappedFiniteFieldNorm

variable {G : Type*} [CommGroup G]

def action (p : ℕ) : G × G →* G × G where
  toFun z := (z.2 ^ p, z.1 ^ p)
  map_one' := by simp
  map_mul' z w := by ext <;> simp [mul_pow]

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => powerSum p k + p ^ (2 * k)

theorem powerSum_eq (p k : ℕ) :
    powerSum p k = ∑ i ∈ Finset.range k, (p ^ 2) ^ i := by
  induction k with
  | zero => simp [powerSum]
  | succ k ih => simp [powerSum, Finset.sum_range_succ, ih, pow_mul]

theorem iterate_even (p k : ℕ) (x : G) :
    (action p)^[2 * k] (x, 1) = (x ^ (p ^ (2 * k)), 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hk : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hk, Function.iterate_add_apply]
    change (action p)^[2 * k] ((action p) ((action p) (x, 1))) = _
    have hswap : (action p) ((action p) (x, 1)) = (x ^ (p ^ 2), 1) := by
      simp [action, pow_two, pow_mul]
    rw [hswap]
    rw [ih]
    apply congrArg (fun z : G => (z, (1 : G)))
    change (x ^ (p ^ 2)) ^ (p ^ (2 * k)) = x ^ (p ^ (2 * k + 2))
    rw [← pow_mul, pow_add, Nat.mul_comm (p ^ 2) (p ^ (2 * k))]

theorem iterate_odd (p k : ℕ) (x : G) :
    (action p)^[2 * k + 1] (x, 1) = (1, x ^ (p ^ (2 * k + 1))) := by
  rw [Function.iterate_succ_apply', iterate_even]
  simp [action, pow_succ, pow_mul]

theorem norm_even (p k : ℕ) (x : G) :
    LangNormCarrier.twistedProduct (action p) (x, 1) (2 * k) =
      (x ^ powerSum p k, (x ^ powerSum p k) ^ p) := by
  induction k with
  | zero => ext <;> simp [LangNormCarrier.twistedProduct, powerSum]
  | succ k ih =>
    have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk, LangNormCarrier.twistedProduct, LangNormCarrier.twistedProduct,
      ih, iterate_even, iterate_odd]
    ext <;> simp [powerSum, pow_add, mul_pow, pow_succ, pow_mul]

section Field

variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Finite E]
    (p : ℕ) (hcard : Nat.card K = p ^ 2)

include hcard in
/-- Every actual element of the quadratic base field is a norm of a
literal pair (x,1) under the p-swapping action. -/
theorem exists_norm (a : Kˣ) :
    ∃ x : Eˣ,
      LangNormCarrier.twistedProduct (action p) (x, 1) (2 * Module.finrank K E) =
        (Units.map (algebraMap K E) a, (Units.map (algebraMap K E) a) ^ p) := by
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective K E a
  refine ⟨x, ?_⟩
  rw [norm_even]
  have he : x ^ powerSum p (Module.finrank K E) = Units.map (algebraMap K E) a := by
    apply Units.ext
    have hn := FiniteField.algebraMap_norm_eq_pow_sum K E (x : E)
    have hval : Algebra.norm K (x : E) = (a : K) := congrArg Units.val hx
    rw [hval, hcard, ← powerSum_eq] at hn
    exact hn.symm
  rw [he]

end Field
end Feit.SwappedFiniteFieldNorm
