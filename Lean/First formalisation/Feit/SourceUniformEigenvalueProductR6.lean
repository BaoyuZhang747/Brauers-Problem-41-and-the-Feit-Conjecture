import Feit.OrdinaryUniformRootCosetR6
import Feit.ScalarRootJoinCongruenceR3
import Feit.CyclotomicStandardRoots

/-! The actual distinct root-coset product and the uniform source half-term.
The exponential normalization is the explicit choice at source line 34.
No value of beta or of an ambient character is assumed or evaluated. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformEigenvalueProductR6
open OrdinaryUniformRootCosetR6 ScalarRootJoinCongruenceR3

variable {L : Type*} [Field L] (k : ℕ) [NeZero k]
local instance rootsFintype : Fintype (rootsOfUnity k L) := Fintype.ofFinite _
local instance cosetFintype (lam : Lˣ) : Fintype (coset k lam) := Fintype.ofFinite _

theorem roots_product : (∏ z : rootsOfUnity k L, z.val) = (-1 : Lˣ) ^ (k - 1) := by
  classical
  rcases Nat.even_or_odd k with hk | hk
  · let m : rootsOfUnity k L := ⟨-1, hk.neg_one_pow⟩
    have hp : (∏ z ∈ (Finset.univ : Finset (rootsOfUnity k L)).erase m, z.val) = 1 := by
      refine Finset.prod_involution (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
      · intro z _
        simp
      · intro z hz hzne he
        have hv : z.val⁻¹ = z.val := congrArg Subtype.val he
        rcases (Units.inv_eq_self_iff z.val).mp hv with h1 | hm
        · exact hzne h1
        · exact (Finset.mem_erase.mp hz).1 (Subtype.ext hm)
      · intro z hz
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro he
        have hzval : z.val = -1 := by
          have h := congrArg (fun w : rootsOfUnity k L => w.val⁻¹) he
          simpa [m] using h
        exact (Finset.mem_erase.mp hz).1 (Subtype.ext hzval)
      · intro z _
        simp
    have hpred : Odd (k - 1) := Nat.odd_iff.mpr (by
      have := Nat.even_iff.mp hk
      have := NeZero.pos k
      omega)
    rw [hpred.neg_one_pow]
    calc
      _ = m.val * ∏ z ∈ (Finset.univ : Finset (rootsOfUnity k L)).erase m, z.val := by
        rw [Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      _ = -1 := by rw [hp, mul_one]
  · have hp : (∏ z : rootsOfUnity k L, z.val) = 1 := by
      refine Finset.prod_involution (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
      · intro z _
        simp
      · intro z _ hzne he
        have hv : z.val⁻¹ = z.val := congrArg Subtype.val he
        rcases (Units.inv_eq_self_iff z.val).mp hv with h1 | hm
        · exact hzne h1
        · have hz : z.val ^ k = 1 := z.property
          rw [hm, hk.neg_one_pow] at hz
          exact hzne (hm.trans hz)
      · intro z _
        exact Finset.mem_univ _
      · intro z _
        simp
    have hpred : Even (k - 1) := Nat.even_iff.mpr (by
      have := Nat.odd_iff.mp hk
      omega)
    rw [hp, hpred.neg_one_pow]

def eigenvalueProduct (lam : Lˣ) : Lˣ := ∏ x : coset k lam, x.val

theorem eigenvalueProduct_eq (lam : Lˣ) :
    eigenvalueProduct k lam = lam ^ Nat.card (rootsOfUnity k L) * (-1 : Lˣ) ^ (k - 1) := by
  unfold eigenvalueProduct
  rw [← Equiv.prod_comp (rootsCosetEquiv k lam) (fun x : coset k lam => x.val)]
  change (∏ z : rootsOfUnity k L, lam * z.val) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    roots_product, Nat.card_eq_fintype_card]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p) (hkp : k.Coprime p)

include F p ψ hkp in
theorem eigenvalueProduct_source (lam : Lˣ) :
    eigenvalueProduct k lam = lam ^ k * (-1 : Lˣ) ^ (k - 1) := by
  rw [eigenvalueProduct_eq, Nat.card_congr
    (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ k (NeZero.pos k) hkp).toEquiv,
    Complex.card_rootsOfUnity]

theorem eigenvalueProduct_complex (lam : ℂˣ) :
    eigenvalueProduct k lam = lam ^ k * (-1 : ℂˣ) ^ (k - 1) := by
  rw [eigenvalueProduct_eq, Complex.card_rootsOfUnity]

def halfTerm (Q k : ℕ) : ℕ := Q * (k - 1) / 2

def sourceExponent (Q k : ℕ) (ε b : ℤ) : ℤ := ε * b + halfTerm Q k

theorem twice_halfTerm (Q k : ℕ) (hpar : Even Q ∨ Odd k) :
    2 * halfTerm Q k = Q * (k - 1) := by
  have he : Even (Q * (k - 1)) := by
    rcases hpar with hQ | hk
    · exact hQ.mul_right _
    · exact (Nat.even_iff.mpr (by have := Nat.odd_iff.mp hk; omega)).mul_left Q
  exact Nat.mul_div_cancel' he.two_dvd

theorem halfTerm_of_odd (Q k : ℕ) (hk : Odd k) :
    halfTerm Q k = Q * ((k - 1) / 2) := by
  have he : Even (k - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hk; omega)
  exact Nat.mul_div_assoc Q he.two_dvd

theorem primitiveUnit_mul_pow (Q : ℕ) [NeZero Q] :
    primitiveUnit (k * Q) ^ k = primitiveUnit Q := by
  apply Units.ext
  exact congrArg Subtype.val (CanonicalCyclicExtension.primitiveRoot_mul_pow_left k Q)

theorem primitiveUnit_halfTerm (Q : ℕ) [NeZero Q] (hpar : Even Q ∨ Odd k) :
    primitiveUnit Q ^ halfTerm Q k = (-1 : ℂˣ) ^ (k - 1) := by
  apply Units.ext
  change Complex.exp (2 * Real.pi * Complex.I / Q) ^ halfTerm Q k = (-1 : ℂ) ^ (k - 1)
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  have h2 : (2 : ℂ) * halfTerm Q k = Q * ((k - 1 : ℕ) : ℂ) := by
    exact_mod_cast twice_halfTerm Q k hpar
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  field_simp
  linear_combination h2

/-- This uses the literal normalized source choice, not an arbitrary lambda. -/
theorem normalized_eigenvalueProduct (Q : ℕ) [NeZero Q] (ε b : ℤ)
    (hpar : Even Q ∨ Odd k) :
    eigenvalueProduct k (chosenRoot k Q ε b) = primitiveUnit Q ^ sourceExponent Q k ε b := by
  rw [eigenvalueProduct_complex, chosenRoot, ← zpow_natCast _ k, zpow_comm,
    zpow_natCast, primitiveUnit_mul_pow, sourceExponent, zpow_add, zpow_natCast,
    primitiveUnit_halfTerm k Q hpar]

theorem signed_power_factor (Q k : ℕ) (ε b : ℤ) (hε : ε = 1 ∨ ε = -1) (x : ℂˣ) :
    x ^ (ε * sourceExponent Q k ε b) = x ^ b * x ^ (ε * (halfTerm Q k : ℤ)) := by
  have he : ε * sourceExponent Q k ε b = b + ε * (halfTerm Q k : ℤ) := by
    rcases hε with rfl | rfl <;> simp [sourceExponent, add_comm]
  rw [he, zpow_add]

theorem halfTerm_sign (Q k : ℕ) (hpar : Even Q ∨ Odd k) (ε : ℤ)
    (x : ℂˣ) (hx : x ^ Q = 1) :
    x ^ (ε * (halfTerm Q k : ℤ)) = 1 ∨ x ^ (ε * (halfTerm Q k : ℤ)) = -1 := by
  have hpow : (x ^ (ε * (halfTerm Q k : ℤ))) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have he : ε * (halfTerm Q k : ℤ) * (2 : ℤ) = (Q : ℤ) * (ε * (k - 1 : ℕ)) := by
      have ht : (2 : ℤ) * halfTerm Q k = (Q : ℤ) * (k - 1 : ℕ) := by
        exact_mod_cast twice_halfTerm Q k hpar
      linear_combination ε * ht
    norm_num only [Nat.cast_ofNat] at *
    rw [he, zpow_mul, zpow_natCast, hx, one_zpow]
  have hv := congrArg Units.val hpow
  change ((x ^ (ε * (halfTerm Q k : ℤ)) : ℂˣ) : ℂ) ^ 2 = 1 at hv
  rcases sq_eq_one_iff.mp hv with h1 | hm
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hm)

theorem signed_power_rat_mul (Q k : ℕ) (hpar : Even Q ∨ Odd k)
    (ε b : ℤ) (hε : ε = 1 ∨ ε = -1) (x : ℂˣ) (hx : x ^ Q = 1) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧
      ((x ^ (ε * sourceExponent Q k ε b) : ℂˣ) : ℂ) = (c : ℂ) * (x : ℂ) ^ b := by
  rcases halfTerm_sign Q k hpar ε x hx with hs | hs
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [signed_power_factor Q k ε b hε x, hs]
    simp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [signed_power_factor Q k ε b hε x, hs]
    simp

theorem halfTerm_power_of_odd (Q k : ℕ) (hk : Odd k) (ε : ℤ)
    (x : ℂˣ) (hx : x ^ Q = 1) : x ^ (ε * (halfTerm Q k : ℤ)) = 1 := by
  rw [halfTerm_of_odd Q k hk, Nat.cast_mul]
  rw [show ε * ((Q : ℤ) * ((k - 1) / 2 : ℕ)) =
    (Q : ℤ) * (ε * ((k - 1) / 2 : ℕ)) by ring,
    zpow_mul, zpow_natCast, hx, one_zpow]

theorem characteristic_two_halfTerm (Q k : ℕ) (hkp : k.Coprime 2) (ε : ℤ)
    (x : ℂˣ) (hx : x ^ Q = 1) : x ^ (ε * (halfTerm Q k : ℤ)) = 1 :=
  halfTerm_power_of_odd Q k hkp.odd_of_right ε x hx

end Feit.SourceUniformEigenvalueProductR6
