import Feit.SourceTorusExponentCoordinatesR7
import Feit.SourceCycleLatticePairingR7

/-! The literal permutation-cycle evaluation for forward primal and inverse
dual scalar tuples. Both actual fixed-torus points and the lattice exponents
are constructed. This compares only the existing SAME-psi rank-one pairing
with its cycle monomial; no ambient toral-column convention is invoked. -/

noncomputable section
open scoped BigOperators
namespace Feit.SourcePermutationCyclePairingR7

variable (I T : Type*) [CommGroup T] (v : Equiv.Perm I) (Q : ℤ)

theorem forward_power (t : I → T) (ht : ∀ i, t (v i) = t i ^ Q)
    (r : ℕ) (i : I) : t (v^[r] i) = t i ^ (Q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ht, ih, ← zpow_mul, pow_succ]

theorem inverse_power (s : I → T) (hs : ∀ i, s (v i) ^ Q = s i)
    (r : ℕ) (i : I) : s (v^[r] i) ^ (Q ^ r) = s i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', zpow_mul, hs, ih]

open FiniteTorusCharacterFourierR3 SourceTorusExponentCoordinatesR7

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

def primalPoint (t : I → Lˣ) (ht : ∀ i, t (v i) = t i ^ Q)
    (r : ℕ) (i : I) (hr : v^[r] i = i) : fixedTorus φ r :=
  ⟨t i, by
    change φ^[r] (t i) = t i
    rw [← aut_pow_apply, ScalarTorusNormR3.aut_pow_zpow φ Q hφ]
    exact (forward_power I Lˣ v Q t ht r i).symm.trans (congrArg t hr)⟩

def dualPoint (s : I → Lˣ) (hs : ∀ i, s (v i) ^ Q = s i)
    (r : ℕ) (i : I) (hr : v^[r] i = i) : fixedTorus φ r :=
  ⟨s i, by
    change φ^[r] (s i) = s i
    rw [← aut_pow_apply, ScalarTorusNormR3.aut_pow_zpow φ Q hφ]
    simpa only [hr] using inverse_power I Lˣ v Q s hs r i⟩

theorem primalPoint_value (t : I → Lˣ) (ht : ∀ i, t (v i) = t i ^ Q)
    (r : ℕ) (i : I) (hr : v^[r] i = i) :
    (primalPoint I v Q L φ hφ t ht r i hr).val = t i := rfl

theorem dualPoint_value (s : I → Lˣ) (hs : ∀ i, s (v i) ^ Q = s i)
    (r : ℕ) (i : I) (hr : v^[r] i = i) :
    (dualPoint I v Q L φ hφ s hs r i hr).val = s i := rfl

theorem pairing_cycle (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)
    (s : I → rootsOfUnity h L) (hs : ∀ i, (s (v i)).val ^ Q = (s i).val)
    (t : I → Lˣ) (ht : ∀ i, t (v i) = t i ^ Q)
    (r : ℕ) (hrpos : 0 < r) (i : I) (hr : v^[r] i = i) :
    SourceScalarTorusPairingR4.pairing L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ r hrpos
      (dualPoint I v Q L φ hφ (fun j => (s j).val) hs r i hr)
      (primalPoint I v Q L φ hφ t ht r i hr) =
      (ψ (∏ j ∈ Finset.range r, t (v^[j] i) ^
        latticeCoefficient F L p ψ h hh hp I v Q s (v^[j] i))).val := by
  let a : ℕ → ℤ := fun j => exponent F L p ψ h hh hp (s (v^[j] i))
  let b : ℕ → ℤ := fun j => latticeCoefficient F L p ψ h hh hp I v Q s (v^[j] i)
  have ha : a r = a 0 := by simp only [a, hr, Function.iterate_zero, id_eq]
  have hb : ∀ j < r, Q * a (j + 1) - a j = (h : ℤ) * b j := by
    intro j _
    simpa only [a, b, Function.iterate_succ_apply'] using
      lattice_relation F L p ψ h hh hp I v Q s hs (v^[j] i)
  have hpsi :
      (ψ (dualPoint I v Q L φ hφ (fun j => (s j).val) hs r i hr).val).val =
        SignedComplexRootsR4.root (h : ℤ) ^ a 0 :=
    exponent_psi F L p ψ h hh hp (s i)
  rw [SourceCycleLatticePairingR7.pairing_eq_cycle_product
    L p φ Q hφ hQ F ψ r hrpos h hh a b ha hb _ hpsi]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  change (t i ^ (Q ^ j)) ^ b j = t (v^[j] i) ^ b j
  rw [forward_power I Lˣ v Q t ht]

end Feit.SourcePermutationCyclePairingR7
