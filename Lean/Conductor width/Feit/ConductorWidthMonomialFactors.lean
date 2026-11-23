import Feit.ConductorWidthMonomialGauss

/-! # Rational coefficients and the binary support products

These identities retain the exact local trace sums. The nonzero values at
the unit argument one exhibit every binary support in the constructed
character; arbitrary values are rational multiples of the same products.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

theorem bit_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hb := ZMod.val_lt b
  by_cases h : b.val = 0
  · left; exact ZMod.val_injective 2 h
  · right
    apply ZMod.val_injective 2
    change b.val = 1
    omega

variable (p : ℕ) [Fact p.Prime]

def localRationalFactor (b : ZMod 2) (j : ZMod p) : ℚ :=
  if b = 0 then (if j = 0 then ((p - 1 : ℕ) : ℚ) else -1)
  else quadraticChar (ZMod p) j

theorem localTraceFactor_rational (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) (b : ZMod 2) (j : ZMod p) :
    localTraceFactor p ψ b j =
      (localRationalFactor p b j : ℂ) * quadraticGauss p ψ ^ b.val := by
  rcases bit_zero_or_one b with rfl | rfl
  · rw [localTraceFactor_zero_bit p ψ hψ]
    by_cases hj : j = 0 <;> simp [localRationalFactor, hj]
  · rw [localTraceFactor_one_bit p hp ψ]
    by_cases hj : j = 0
    · subst j
      simp [localRationalFactor, MulChar.map_zero]
    · simp [localRationalFactor, hj, quadraticComplex_apply, ZMod.val_one]

theorem localRationalFactor_one_ne_zero (b : ZMod 2) :
    localRationalFactor p b 1 ≠ 0 := by
  simp only [localRationalFactor, one_ne_zero, if_false, map_one]
  split_ifs <;> norm_num

variable {I : Type*} [Fintype I]

def binaryProduct (z : I → ℂ) (b : I → ZMod 2) : ℂ := ∏ i, z i ^ (b i).val

def binarySupport (b : I → ZMod 2) : Finset I :=
  Finset.univ.filter (fun i => b i ≠ 0)

theorem binaryProduct_eq_support (z : I → ℂ) (b : I → ZMod 2) :
    binaryProduct z b = ∏ i ∈ binarySupport b, z i := by
  classical
  rw [binaryProduct, binarySupport, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  rcases bit_zero_or_one (b i) with hi | hi <;> simp [hi, ZMod.val_one]

theorem binaryProduct_ne_zero {z : I → ℂ} (hz : ∀ i, z i ≠ 0) (b : I → ZMod 2) :
    binaryProduct z b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hz i))

theorem localTraceFactors_product (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (hq : ∀ i, q i ≠ 2) (ψ : ∀ i, AddChar (ZMod (q i)) ℂ)
    (hψ : ∀ i, (ψ i).IsPrimitive) (b : I → ZMod 2) (j : ∀ i, ZMod (q i)) :
    (∏ i, localTraceFactor (q i) (ψ i) (b i) (j i)) =
      ((∏ i, localRationalFactor (q i) (b i) (j i) : ℚ) : ℂ) *
        binaryProduct (fun i => quadraticGauss (q i) (ψ i)) b := by
  simp_rw [localTraceFactor_rational _ (hq _) _ (hψ _)]
  rw [Finset.prod_mul_distrib]
  simp only [Rat.cast_prod, binaryProduct]

theorem localTraceFactors_one (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (hq : ∀ i, q i ≠ 2) (ψ : ∀ i, AddChar (ZMod (q i)) ℂ)
    (hψ : ∀ i, (ψ i).IsPrimitive) (b : I → ZMod 2) :
    ∃ r : ℚ, r ≠ 0 ∧ (∏ i, localTraceFactor (q i) (ψ i) (b i) 1) =
      (r : ℂ) * binaryProduct (fun i => quadraticGauss (q i) (ψ i)) b := by
  refine ⟨∏ i, localRationalFactor (q i) (b i) 1,
    Finset.prod_ne_zero_iff.mpr (fun i _ => localRationalFactor_one_ne_zero (q i) (b i)), ?_⟩
  exact localTraceFactors_product q hq ψ hψ b (fun _ => 1)

end Feit.ConductorWidth.Monomial
