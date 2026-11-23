import Feit.E8RealOddOriginalFixedQuotientR50
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement

/-! Rational conjugators of two generators of the SAME cyclic parameter
subgroup normalize its full geometric centralizer. The inverse-conjugation
orientation is that of the actual lower induction criterion. Rationality
is retained by intersection with the literal fixed subgroup. No Jordan
classification, rational lift or normalizer-membership outcome is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalConjugatorNormalizerR50

variable {G : Type*} [Group G]

theorem original_centralizer_of_same_zpowers (s t : G)
    (h : Subgroup.zpowers t = Subgroup.zpowers s) :
    Subgroup.centralizer ({t} : Set G) = Subgroup.centralizer ({s} : Set G) := by
  calc
    _ = Subgroup.centralizer (Subgroup.zpowers t : Set G) := by
      rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    _ = Subgroup.centralizer (Subgroup.zpowers s : Set G) := by rw [h]
    _ = _ := by rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

theorem original_coprime_power_centralizer (s : G) (k : ℕ)
    (hk : k.Coprime (orderOf s)) :
    Subgroup.centralizer ({s ^ k} : Set G) = Subgroup.centralizer ({s} : Set G) := by
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := s) hk
  ext x
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have hh := (show Commute x (s ^ k) from h).pow_right j
    simpa only [hj] using hh.eq
  · intro h
    exact (show Commute x s from h).pow_right k

theorem original_inverse_conjugator_normalizes (X : Subgroup G) (t u a : G)
    (ht : Subgroup.centralizer ({t} : Set G) = X)
    (hu : Subgroup.centralizer ({u} : Set G) = X)
    (hconj : a⁻¹ * t * a = u) :
    a ∈ Subgroup.normalizer (X : Set G) := by
  have hua : MulAut.conj a u = t := by
    change a * u * a⁻¹ = t
    rw [← hconj]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  change x ∈ X ↔ MulAut.conj a x ∈ X
  constructor
  · intro hx
    rw [← hu, Subgroup.mem_centralizer_singleton_iff] at hx
    rw [← ht, Subgroup.mem_centralizer_singleton_iff]
    simpa only [map_mul, hua] using congrArg (MulAut.conj a) hx
  · intro hx
    rw [← ht, Subgroup.mem_centralizer_singleton_iff] at hx
    rw [← hu, Subgroup.mem_centralizer_singleton_iff]
    apply (MulAut.conj a).injective
    simpa only [map_mul, hua] using hx

theorem original_rational_coprime_conjugator (s a : G) (k l : ℕ)
    (hk : k.Coprime (orderOf s)) (hl : l.Coprime (orderOf s))
    (F : G →* G) (hF : F a = a) (hconj : a⁻¹ * s ^ k * a = s ^ l) :
    a ∈ Subgroup.normalizer (Subgroup.centralizer ({s} : Set G) : Set G) ⊓
      E8RealOddOriginalFixedQuotientR50.fixed F := by
  exact ⟨original_inverse_conjugator_normalizes _ (s ^ k) (s ^ l) a
    (original_coprime_power_centralizer s k hk)
    (original_coprime_power_centralizer s l hl) hconj, hF⟩

set_option pp.maxSteps 20000 in
#check original_centralizer_of_same_zpowers
set_option pp.maxSteps 20000 in
#check original_coprime_power_centralizer
set_option pp.maxSteps 20000 in
#check original_inverse_conjugator_normalizes
set_option pp.maxSteps 20000 in
#check original_rational_coprime_conjugator
end Feit.E8RealOddOriginalConjugatorNormalizerR50
