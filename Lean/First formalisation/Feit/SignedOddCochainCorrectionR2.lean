import Feit.ProjectiveCochains
import Feit.CyclotomicClosure
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Signed odd cochain correction

Auxiliary algebra for `duality_return.tex`, lines 77--110. The virtual
dimension is an arbitrary odd integer, including negative integers.
The factor, coefficient-return and scalar equations are explicit auxiliary
premises here; their derivation from the actual projective and virtual
representations is not assumed to be a completed source theorem.

The cochain is chosen before every coefficient automorphism. Finite-order
preservation and a single finite roots-of-unity coefficient group are proved
for its actual values. The final specialization uses the concrete
`cyclotomicClosure`, without choosing an automorphism of all complex numbers.
-/

noncomputable section
open scoped BigOperators
namespace Feit.SignedOddCochainCorrectionR2
open ProjectiveCochains

theorem signed_exponent (m : ℤ) (hm : Odd m) :
    -m + 2 * ((m - 1) / 2) = -1 := by
  obtain ⟨t, ht⟩ := hm
  omega

theorem signed_power {U : Type*} [Group U] (x : U) (m : ℤ) (hm : Odd m) :
    x ^ (-m) * (x ^ (2 : ℕ)) ^ ((m - 1) / 2) = x⁻¹ := by
  rw [← zpow_natCast x 2, ← zpow_mul, ← zpow_add]
  change x ^ (-m + 2 * ((m - 1) / 2)) = x⁻¹
  rw [signed_exponent m hm, zpow_neg_one]

/-- The single signed correction, defined independently of all coefficient
automorphisms and all centralizer elements. -/
def correction {Q U : Type*} [Group U] (h c : Q → U) (m : ℤ) (q : Q) : U :=
  h q * c q ^ ((m - 1) / 2)

section Cochains
variable {Q K : Type*} [Monoid Q] [Field K]
  (h c : Q → Kˣ) (m : ℤ) (hm : Odd m)

theorem correction_coboundary (q r : Q) :
    coboundary (correction h c m) q r =
      coboundary h q r * coboundary c q r ^ ((m - 1) / 2) := by
  simp [correction, coboundary, mul_zpow, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

include hm in
theorem factor (α : Q → Q → Kˣ)
    (hh : ∀ q r, coboundary h q r = α q r ^ (-m))
    (hc : ∀ q r, coboundary c q r = α q r ^ (2 : ℕ)) (q r : Q) :
    coboundary (correction h c m) q r = (α q r)⁻¹ := by
  rw [correction_coboundary, hh, hc]
  exact signed_power _ m hm

theorem correction_one (hh : h 1 = 1) (hc : c 1 = 1) : correction h c m 1 = 1 := by
  simp only [correction, hh, hc, one_zpow, mul_one]

end Cochains

section CoefficientReturns
variable {Q K : Type*} [Field K] (h c : Q → Kˣ) (m : ℤ)

theorem correction_ratio (σ : K ≃+* K) (q : Q) :
    unitAction σ (correction h c m q) / correction h c m q =
      (unitAction σ (h q) / h q) *
        (unitAction σ (c q) / c q) ^ ((m - 1) / 2) := by
  simp [correction, map_mul, map_zpow, mul_zpow, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

theorem coefficient_return (hm : Odd m) (σ : K ≃+* K) (r : Q → Kˣ)
    (hh : ∀ q, unitAction σ (h q) / h q = r q ^ (-m))
    (hc : ∀ q, unitAction σ (c q) / c q = r q ^ (2 : ℕ)) (q : Q) :
    unitAction σ (correction h c m q) / correction h c m q = (r q)⁻¹ := by
  rw [correction_ratio, hh, hc]
  exact signed_power _ m hm

theorem scalar (hm : Odd m) (q : Q) (e : Kˣ)
    (hh : h q = e ^ (-m)) (hc : c q = e ^ (2 : ℕ)) :
    correction h c m q = e⁻¹ := by
  rw [correction, hh, hc]
  exact signed_power _ m hm

end CoefficientReturns

section Simultaneous
variable {Q Γ Z K : Type*} [Monoid Q] [Field K]

/-- One chosen cochain simultaneously corrects the actual factor, every
specified coefficient return, and every specified centralizer scalar.
The identities are explicitly auxiliary premises, not source existence data. -/
theorem simultaneous (h c : Q → Kˣ) (m : ℤ) (hm : Odd m)
    (α : Q → Q → Kˣ) (σ : Γ → K ≃+* K) (r : Γ → Q → Kˣ)
    (j : Z → Q) (e : Z → Kˣ)
    (hhf : ∀ q t, coboundary h q t = α q t ^ (-m))
    (hcf : ∀ q t, coboundary c q t = α q t ^ (2 : ℕ))
    (hhr : ∀ γ q, unitAction (σ γ) (h q) / h q = r γ q ^ (-m))
    (hcr : ∀ γ q, unitAction (σ γ) (c q) / c q = r γ q ^ (2 : ℕ))
    (hhs : ∀ z, h (j z) = e z ^ (-m))
    (hcs : ∀ z, c (j z) = e z ^ (2 : ℕ)) :
    (∀ q t, coboundary (correction h c m) q t = (α q t)⁻¹) ∧
    (∀ γ q, unitAction (σ γ) (correction h c m q) / correction h c m q = (r γ q)⁻¹) ∧
    (∀ z, correction h c m (j z) = (e z)⁻¹) :=
  ⟨factor h c m hm α hhf hcf,
    fun γ => coefficient_return h c m hm (σ γ) (r γ) (hhr γ) (hcr γ),
    fun z => scalar h c m hm (j z) (e z) (hhs z) (hcs z)⟩

end Simultaneous

section Roots
variable {Q K : Type*} [Field K] (h c : Q → Kˣ) (m : ℤ)

theorem isOfFinOrder (q : Q) (hh : IsOfFinOrder (h q)) (hc : IsOfFinOrder (c q)) :
    IsOfFinOrder (correction h c m q) := hh.mul hc.zpow

/-- Negative integer powers stay in the same concrete roots subgroup. -/
theorem mem_rootsOfUnity (n : ℕ) (q : Q)
    (hh : h q ∈ rootsOfUnity n K) (hc : c q ∈ rootsOfUnity n K) :
    correction h c m q ∈ rootsOfUnity n K :=
  (rootsOfUnity n K).mul_mem hh ((rootsOfUnity n K).zpow_mem hc _)

/-- All three cochains have values in one positive finite roots subgroup.
The exponent is constructed from the finitely many actual element orders. -/
theorem exists_common_roots [Finite Q]
    (hh : ∀ q, IsOfFinOrder (h q)) (hc : ∀ q, IsOfFinOrder (c q)) :
    ∃ n : ℕ, 0 < n ∧
      (∀ q, h q ∈ rootsOfUnity n K) ∧ (∀ q, c q ∈ rootsOfUnity n K) ∧
      (∀ q, correction h c m q ∈ rootsOfUnity n K) := by
  classical
  let := Fintype.ofFinite Q
  let n := ∏ q : Q, orderOf (h q) * orderOf (c q)
  have hn : 0 < n := Finset.prod_pos (fun q _ =>
    Nat.mul_pos (hh q).orderOf_pos (hc q).orderOf_pos)
  have hmem (q : Q) : h q ∈ rootsOfUnity n K := by
    apply (_root_.mem_rootsOfUnity n (h q)).mpr
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (dvd_mul_right (orderOf (h q)) (orderOf (c q))).trans
      (Finset.dvd_prod_of_mem (fun t : Q => orderOf (h t) * orderOf (c t)) (Finset.mem_univ q))
  have cmem (q : Q) : c q ∈ rootsOfUnity n K := by
    apply (_root_.mem_rootsOfUnity n (c q)).mpr
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (dvd_mul_left (orderOf (c q)) (orderOf (h q))).trans
      (Finset.dvd_prod_of_mem (fun t : Q => orderOf (h t) * orderOf (c t)) (Finset.mem_univ q))
  exact ⟨n, hn, hmem, cmem, fun q => mem_rootsOfUnity h c m n q (hmem q) (cmem q)⟩

end Roots

/-- Concrete cyclotomic specialization: the corrected unit values lie in an
actual finite coefficient group for a common finite cover. -/
theorem cyclotomic_finite_coefficients {Q : Type*} [Finite Q]
    (h c : Q → cyclotomicClosureˣ) (m : ℤ)
    (hh : ∀ q, IsOfFinOrder (h q)) (hc : ∀ q, IsOfFinOrder (c q)) :
    ∃ n : ℕ, 0 < n ∧ Finite (rootsOfUnity n cyclotomicClosure) ∧
      ∀ q, correction h c m q ∈ rootsOfUnity n cyclotomicClosure := by
  obtain ⟨n, hn, _, _, hk⟩ := exists_common_roots h c m hh hc
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨n, hn, inferInstance, hk⟩

end Feit.SignedOddCochainCorrectionR2
