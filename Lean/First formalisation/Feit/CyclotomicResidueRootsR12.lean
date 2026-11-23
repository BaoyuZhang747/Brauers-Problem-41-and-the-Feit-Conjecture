import Feit.PrimeToResidueTorsion
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.Factorization.Basic

/-! Residue congruence is derived from the coefficient action on roots of
prime-to-p order. The p-primary power is removed by injectivity of Frobenius
in the residue field. No invariance of the chosen prime is assumed. -/
noncomputable section
namespace Feit.CyclotomicResidueRootsR12

variable {O k : Type*} [CommRing O] [IsDomain O] [Field k]
  (p : ℕ) [Fact p.Prime] [CharP k p] (f : O →+* k) (σ : O →+* O)

theorem root_residue_eq
    (hfix : ∀ (m : ℕ), p.Coprime m → ∀ z : O, z ^ m = 1 → σ z = z)
    {n : ℕ} (hn : n ≠ 0) {z : O} (hz : z ^ n = 1) :
    f (σ z) = f z := by
  have hpow : (z ^ (p ^ n.factorization p)) ^ ordCompl[p] n = 1 := by
    rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
    exact hz
  have hs := hfix (ordCompl[p] n) (Nat.coprime_ordCompl Fact.out hn)
    (z ^ (p ^ n.factorization p)) hpow
  apply iterateFrobenius_inj k p (n.factorization p)
  change f (σ z) ^ (p ^ n.factorization p) = f z ^ (p ^ n.factorization p)
  simpa only [map_pow] using congrArg f hs

theorem sum_roots_residue_eq
    (hfix : ∀ (m : ℕ), p.Coprime m → ∀ z : O, z ^ m = 1 → σ z = z)
    {n : ℕ} (hn : n ≠ 0) (s : Multiset O)
    (hs : ∀ z ∈ s, z ^ n = 1) : f (σ s.sum) = f s.sum := by
  revert hs
  induction s using Multiset.induction_on with
  | empty => intro hs; simp
  | @cons z s ih =>
    intro hs
    have hz := root_residue_eq p f σ hfix hn (hs z (by simp))
    have ht := ih (fun x hx => hs x (by simp only [Multiset.mem_cons]; exact Or.inr hx))
    simpa only [Multiset.sum_cons, map_add] using congrArg₂ (· + ·) hz ht

theorem root_residue_ne_one
    {n : ℕ} (hn : n ≠ 0) {z : O} (hz : z ^ n = 1)
    (hregular : z ^ (p ^ n.factorization p) ≠ 1) : f z ≠ 1 := by
  intro hred
  apply hregular
  have hm : ((ordCompl[p] n : ℕ) : k) ≠ 0 :=
    (CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_ordCompl Fact.out hn)
  apply PrimeToResidueTorsion.eq_one f hm
  · rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
    exact hz
  · simp only [map_pow, hred, one_pow]

theorem twisted_sum_residue_zero
    (hfix : ∀ (m : ℕ), p.Coprime m → ∀ z : O, z ^ m = 1 → σ z = z)
    {n : ℕ} (hn : n ≠ 0) (s : Multiset O)
    (hs : ∀ z ∈ s, z ^ n = 1)
    {m : ℕ} (hm : m ≠ 0) {ω : O} (hω : ω ^ m = 1)
    (hregular : ω ^ (p ^ m.factorization p) ≠ 1)
    (htwist : σ s.sum = ω * s.sum) : f s.sum = 0 := by
  have hne := root_residue_ne_one p f hm hω hregular
  have he : f ω * f s.sum = f s.sum := by
    simpa only [htwist, map_mul] using sum_roots_residue_eq p f σ hfix hn s hs
  have hz : (f ω - 1) * f s.sum = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

end Feit.CyclotomicResidueRootsR12
