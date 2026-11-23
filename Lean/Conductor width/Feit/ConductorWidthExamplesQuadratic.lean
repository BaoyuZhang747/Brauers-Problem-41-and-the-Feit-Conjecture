import Feit.ConductorWidthExamplesCode
import Feit.ConductorWidthUnitaryGauss
import Feit.ConductorWidthMonomialConductor
import Mathlib.Analysis.Real.Sqrt

/-! Literal quadratic value fields in the three-prime example. Square
identities identify the fields independently of choices of Gauss-sum sign. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Examples
open ConductorWidthUnitary Monomial

local instance examplesQuadraticPrimes (i : Fin 3) : Fact (primes3 i).Prime := ⟨primes3_prime i⟩
local instance examplesQuadraticPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance examplesQuadraticPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance examplesQuadraticPrime67 : Fact (Nat.Prime 67) := ⟨by decide⟩

def quadraticValueField (d : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(Real.sqrt (d : ℝ) : ℂ)}

def threeRoots (i : Fin 3) : ℂ := gaussRoot (primes3 i)

theorem adjoin_eq_of_square (x y : ℂ) (h : x^2 = y^2) :
    IntermediateField.adjoin ℚ {x} = IntermediateField.adjoin ℚ {y} := by
  obtain he | he := sq_eq_sq_iff_eq_or_eq_neg.mp h
  · rw [he]
  · rw [he]
    simpa using adjoin_rational_mul (-1) (by norm_num) y

theorem adjoin_eq_quadratic (x : ℂ) (d : ℕ) (h : x^2 = (d : ℂ)) :
    IntermediateField.adjoin ℚ {x} = quadraticValueField d := by
  apply adjoin_eq_of_square
  calc
    x^2 = (d : ℂ) := h
    _ = (Real.sqrt (d : ℝ) : ℂ)^2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      simp
theorem three_field_zero :
    IntermediateField.adjoin ℚ {binaryProduct threeRoots (![0, 0, 0] : Fin 3 → Code.F₂)} = ⊥ := by
  simp [binaryProduct, Fin.prod_univ_succ]

theorem three_field_21 :
    IntermediateField.adjoin ℚ {binaryProduct threeRoots (![1, 1, 0] : Fin 3 → Code.F₂)} =
      quadraticValueField 21 := by
  apply adjoin_eq_quadratic
  have h3 := gaussRoot_square 3 (Or.inl rfl)
  have h7 := gaussRoot_square 7 (Or.inr (by decide))
  norm_num [binaryProduct, threeRoots, primes3, Fin.prod_univ_succ, ZMod.val_one_eq_one_mod, mul_pow, h3, h7]

theorem three_field_201 :
    IntermediateField.adjoin ℚ {binaryProduct threeRoots (![1, 0, 1] : Fin 3 → Code.F₂)} =
      quadraticValueField 201 := by
  apply adjoin_eq_quadratic
  have h3 := gaussRoot_square 3 (Or.inl rfl)
  have h67 := gaussRoot_square 67 (Or.inr (by decide))
  norm_num [binaryProduct, threeRoots, primes3, Fin.prod_univ_succ, ZMod.val_one_eq_one_mod, mul_pow, h3, h67]

theorem three_field_469 :
    IntermediateField.adjoin ℚ {binaryProduct threeRoots (![0, 1, 1] : Fin 3 → Code.F₂)} =
      quadraticValueField 469 := by
  apply adjoin_eq_quadratic
  have h7 := gaussRoot_square 7 (Or.inr (by decide))
  have h67 := gaussRoot_square 67 (Or.inr (by decide))
  norm_num [binaryProduct, threeRoots, primes3, Fin.prod_univ_succ, ZMod.val_one_eq_one_mod, mul_pow, h7, h67]

theorem three_word_fields :
    Set.range (fun b : threeCode => IntermediateField.adjoin ℚ {binaryProduct threeRoots b.val}) =
      {⊥, quadraticValueField 21, quadraticValueField 201, quadraticValueField 469} := by
  ext L
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, hx⟩ := b.property
    change IntermediateField.adjoin ℚ {binaryProduct threeRoots b.val} ∈
      ({⊥, quadraticValueField 21, quadraticValueField 201, quadraticValueField 469} : Set (IntermediateField ℚ ℂ))
    rw [← hx]
    rcases three_words x with h | h | h | h
    · rw [h, three_field_zero]; simp
    · rw [h, three_field_21]; simp
    · rw [h, three_field_201]; simp
    · rw [h, three_field_469]; simp
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine ⟨⟨encode2 ![0, 0], _, rfl⟩, ?_⟩
      change IntermediateField.adjoin ℚ {binaryProduct threeRoots (encode2 ![0, 0])} = _
      rw [show encode2 ![0, 0] = (![0, 0, 0] : Fin 3 → Code.F₂) from by decide]
      exact three_field_zero
    · refine ⟨⟨encode2 ![1, 1], _, rfl⟩, ?_⟩
      change IntermediateField.adjoin ℚ {binaryProduct threeRoots (encode2 ![1, 1])} = _
      rw [show encode2 ![1, 1] = (![1, 1, 0] : Fin 3 → Code.F₂) from by decide]
      exact three_field_21
    · refine ⟨⟨encode2 ![1, 0], _, rfl⟩, ?_⟩
      change IntermediateField.adjoin ℚ {binaryProduct threeRoots (encode2 ![1, 0])} = _
      rw [show encode2 ![1, 0] = (![1, 0, 1] : Fin 3 → Code.F₂) from by decide]
      exact three_field_201
    · refine ⟨⟨encode2 ![0, 1], _, rfl⟩, ?_⟩
      change IntermediateField.adjoin ℚ {binaryProduct threeRoots (encode2 ![0, 1])} = _
      rw [show encode2 ![0, 1] = (![0, 1, 1] : Fin 3 → Code.F₂) from by decide]
      exact three_field_469

theorem three_quadratic_conductors :
    conductor (quadraticValueField 21) = 21 ∧
    conductor (quadraticValueField 201) = 201 ∧
    conductor (quadraticValueField 469) = 469 := by
  have hc (b : Fin 3 → Code.F₂) :
      conductor (IntermediateField.adjoin ℚ {binaryProduct threeRoots b}) =
        Code.supportProduct primes3 b :=
    by
      rw [binaryProduct_eq_support]
      exact Feit.ConductorWidthProductConductor.conductor_adjoin_product (binarySupport b)
        primes3 threeRoots (fun i _ => primes3_prime i) primes3_injective.injOn
        (fun i _ => gaussRoot_mem_cyclotomic (primes3 i))
        (fun i _ => gaussRoot_not_rational (primes3 i) (primes3_admissible i))
  refine ⟨?_, ?_, ?_⟩
  · have h := hc ![1, 1, 0]
    rw [three_field_21] at h
    exact h.trans (by decide)
  · have h := hc ![1, 0, 1]
    rw [three_field_201] at h
    exact h.trans (by decide)
  · have h := hc ![0, 1, 1]
    rw [three_field_469] at h
    exact h.trans (by decide)
end Feit.ConductorWidth.Examples



