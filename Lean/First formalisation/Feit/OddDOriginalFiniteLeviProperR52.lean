import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-! The finite properness deduction in red:d-graph12, lines150-151.
The original proper central torus Levi supplies a missing positive root.
The established order formulas apply to the SAME actual rational Levi
and ambient group. Their p-parts, with the same q and root dictionary,
give strict finite properness. No characteristic-two spectral hypothesis,
fixed ambient rank or assertion that algebraic properness alone implies
finite properness is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalFiniteLeviProperR52

def primePart (p n : ℕ) : ℕ := p ^ n.factorization p

theorem original_positive_root_count_lt
    {Root : Type*} [Fintype Root] (inside : Root → Prop)
    (hmissing : ∃ a, ¬inside a) :
    Nat.card {a : Root // inside a} < Nat.card Root := by
  classical
  obtain ⟨a,ha⟩ := hmissing
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_subtype_lt (p := inside) (x := a) ha

theorem original_finite_rational_Levi_proper
    {Root G : Type*} [Fintype Root] [Group G] [Finite G]
    (inside : Root → Prop) (hmissing : ∃ a, ¬inside a)
    (M : Subgroup G) (p q : ℕ) (hq : 1 < q)
    (hambient : primePart p (Nat.card G) = q ^ Nat.card Root)
    (hLevi : primePart p (Nat.card M) = q ^ Nat.card {a : Root // inside a}) :
    primePart p (Nat.card M) < primePart p (Nat.card G) ∧ M ≠ ⊤ := by
  have hcount := original_positive_root_count_lt inside hmissing
  have hlt : primePart p (Nat.card M) < primePart p (Nat.card G) := by
    rw [hLevi,hambient]
    exact pow_lt_pow_right₀ hq hcount
  refine ⟨hlt,?_⟩
  intro htop
  rw [htop,Subgroup.card_top] at hlt
  exact lt_irrefl _ hlt

end Feit.OddDOriginalFiniteLeviProperR52
