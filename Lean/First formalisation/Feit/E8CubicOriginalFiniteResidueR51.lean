import Feit.CyclotomicCharacterResidueR12

/-! A finite-modulus variant of the retained R12 residue argument. For an
n-th root only roots of order ordCompl[p] n need to be fixed. For an
ordinary character one takes n = Monoid.exponent G, the SAME exponent of
its actual eigenroots. This does not require a globally inertial lift that
fixes roots of every prime-to-p order. The old global APIs remain intact. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalFiniteResidueR51

section Roots
variable {O k : Type*} [CommRing O] [IsDomain O] [Field k]
  (p : ℕ) [Fact p.Prime] [CharP k p] (f : O →+* k) (sigma : O →+* O)

theorem original_root_residue_eq
    {n : ℕ} (hn : n ≠ 0)
    (hfix : ∀ z : O, z ^ ordCompl[p] n = 1 → sigma z = z)
    {z : O} (hz : z ^ n = 1) : f (sigma z) = f z := by
  have hpow : (z ^ (p ^ n.factorization p)) ^ ordCompl[p] n = 1 := by
    rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
    exact hz
  have hs := hfix (z ^ (p ^ n.factorization p)) hpow
  apply iterateFrobenius_inj k p (n.factorization p)
  change f (sigma z) ^ (p ^ n.factorization p) = f z ^ (p ^ n.factorization p)
  simpa only [map_pow] using congrArg f hs

theorem original_sum_roots_residue_eq
    {n : ℕ} (hn : n ≠ 0)
    (hfix : ∀ z : O, z ^ ordCompl[p] n = 1 → sigma z = z)
    (s : Multiset O) (hs : ∀ z ∈ s, z ^ n = 1) :
    f (sigma s.sum) = f s.sum := by
  revert hs
  induction s using Multiset.induction_on with
  | empty => intro hs; simp
  | @cons z s ih =>
    intro hs
    have hz := original_root_residue_eq p f sigma hn hfix (hs z (by simp))
    have ht := ih (fun x hx => hs x (by simp only [Multiset.mem_cons]; exact Or.inr hx))
    simpa only [Multiset.sum_cons, map_add] using congrArg₂ (· + ·) hz ht
end Roots

open CyclotomicCharacterResidueR12
variable {G : Type*} [Group G] [Finite G]
  {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (f : Integers →+* k) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)

theorem original_value_residue_eq
    (hfix : ∀ z : cyclotomicClosure,
      z ^ ordCompl[p] (Monoid.exponent G) = 1 → sigma z = z)
    (chi : OrdinaryIrreducibleCharacter G) (g : G) :
    f (coefficient sigma (value chi g)) = f (value chi g) := by
  apply original_sum_roots_residue_eq p f (coefficient sigma)
    (Monoid.exponent_ne_zero_of_finite (G := G)) _ (eigenRoots chi g) (eigenRoots_pow chi g)
  intro z hz
  apply Subtype.ext
  exact hfix z.val (congrArg (fun x : Integers => x.val) hz)

theorem original_value_residue_zero
    (hfix : ∀ z : cyclotomicClosure,
      z ^ ordCompl[p] (Monoid.exponent G) = 1 → sigma z = z)
    (chi : OrdinaryIrreducibleCharacter G) (g : G)
    {m : ℕ} (hm : 0 < m) (omega : cyclotomicClosure) (homega : omega ^ m = 1)
    (hregular : omega ^ (p ^ m.factorization p) ≠ 1)
    (htwist : sigma (characterInField chi.character (field_le_closure chi) g) =
      omega * characterInField chi.character (field_le_closure chi) g) :
    f (value chi g) = 0 := by
  have hroot : root m hm omega homega ^ (p ^ m.factorization p) ≠ 1 := by
    intro h
    exact hregular (congrArg (fun x : Integers => x.val) h)
  have hne := CyclotomicResidueRootsR12.root_residue_ne_one p f hm.ne'
    (root_pow m hm omega homega) hroot
  have ht : coefficient sigma (value chi g) = root m hm omega homega * value chi g := by
    apply Subtype.ext
    change sigma (value chi g : cyclotomicClosure) = omega * (value chi g : cyclotomicClosure)
    simpa only [value_coe] using htwist
  have he : f (root m hm omega homega) * f (value chi g) = f (value chi g) := by
    simpa only [ht, map_mul] using original_value_residue_eq p f sigma hfix chi g
  have hz : (f (root m hm omega homega) - 1) * f (value chi g) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

end Feit.E8CubicOriginalFiniteResidueR51
