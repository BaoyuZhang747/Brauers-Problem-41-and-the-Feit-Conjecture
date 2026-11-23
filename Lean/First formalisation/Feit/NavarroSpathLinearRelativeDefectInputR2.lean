import Feit.CharacterTypes
import Feit.OuterActions
import Feit.PrimeRegular
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.PGroup

/-! The general linear-character, prime-regular-value corollary of
Navarro--Späth (2014), Lemma 5.6(a), using Notation 5.4 and the value formula
in its proof (printed pages 726--727). The input is a transparent universally
quantified proposition, not an asserted inhabitant. It concerns actual
ordinary irreducibles, actual lying-above, and actual degree prime parts.
No block, block-defect group, rationality or matched-pair conclusion occurs. -/

noncomputable section
namespace Feit.NavarroSpathLinearRelativeDefectInputR2

universe u

/-- The literal prime part of a positive natural number, Mathlib's
`ordProj[p] n`. Character degrees and finite group orders below are positive. -/
def primePart (p n : ℕ) : ℕ := p ^ n.factorization p

theorem primePart_pos (p n : ℕ) : 0 < primePart p n := Nat.ordProj_pos n p

theorem primePart_dvd (p n : ℕ) : primePart p n ∣ n := Nat.ordProj_dvd n p

/-- Every prime power dividing a positive integer divides its stated prime
part, and conversely. This verifies the maximal-prime-power semantics. -/
theorem primePower_dvd_iff (p n k : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ p ^ k ∣ primePart p n := hp.pow_dvd_iff_dvd_ordProj hn

theorem primePart_complement (p n : ℕ) :
    primePart p n * (n / primePart p n) = n := Nat.ordProj_mul_ordCompl_eq_self n p

theorem primePart_complement_coprime (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    p.Coprime (n / primePart p n) := Nat.coprime_ordCompl hp hn

/-- Equality of prime parts is exactly equality of the actual exponents
in the prime factorizations. -/
theorem primePart_eq_iff_factorization_eq (p a b : ℕ) (hp : p.Prime) :
    primePart p a = primePart p b ↔ a.factorization p = b.factorization p :=
  (Nat.pow_right_injective hp.two_le).eq_iff

variable {G : Type u} [Group G]

/-- Defect zero for an actual ordinary irreducible: its degree has the full
prime part of the group order. The published input uses finite groups. -/
def DefectZero (p : ℕ) (χ : Irr G) : Prop :=
  primePart p χ.degree = primePart p (Nat.card G)

/-- Relative defect zero with the actual integral degree ratio. Divisibility
is explicit, so natural-number division never hides a truncation. In the
linear case below it follows immediately from the degree being one. -/
def RelativeDefectZero (p : ℕ) (Z : Subgroup G) [Z.Normal]
    (μ : Irr Z) (χ : Irr G) : Prop :=
  μ.degree ∣ χ.degree ∧
    primePart p (χ.degree / μ.degree) = primePart p (Nat.card (G ⧸ Z))

theorem relativeDefectZero_iff_of_linear (p : ℕ) (Z : Subgroup G) [Z.Normal]
    (μ : Irr Z) (χ : Irr G) (hμ : μ.degree = 1) :
    RelativeDefectZero p Z μ χ ↔
      primePart p χ.degree = primePart p (Nat.card (G ⧸ Z)) := by
  simp only [RelativeDefectZero, hμ, one_dvd, Nat.div_one, true_and]

theorem quotient_card_eq_index (Z : Subgroup G) : Nat.card (G ⧸ Z) = Z.index :=
  Z.index_eq_card.symm

theorem degree_and_order_pos [Finite G] (χ : Irr G) :
    0 < χ.degree ∧ 0 < Nat.card G := ⟨χ.degree_pos, Nat.card_pos⟩

theorem defectZero_iff_factorization_eq (p : ℕ) (hp : p.Prime) (χ : Irr G) :
    DefectZero p χ ↔ χ.degree.factorization p = (Nat.card G).factorization p :=
  primePart_eq_iff_factorization_eq p χ.degree (Nat.card G) hp

/-- Published general input: the linear-mu corollary of Navarro--Späth,
Lemma 5.6(a) and its proof value formula. For a genuine invariant character
triple with normal p-subgroup, an actual character of relative defect zero
comes from a quotient defect-zero character with the same prime-regular
values. No existence of this universally quantified input is asserted here. -/
def LinearRelativeDefectZeroInput : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (G : Type u) [Group G] [Finite G] (Z : Subgroup G) [Z.Normal],
      IsPGroup p Z →
      ∀ (μ : Irr Z), μ.degree = 1 →
        (∀ (g : G) (z : Z), μ (conjugationAction Z g z) = μ z) →
        ∀ (χ : Irr G), Irr.LiesAbove Z.subtype μ χ → RelativeDefectZero p Z μ χ →
          ∃ κ : Irr (G ⧸ Z), DefectZero p κ ∧
            ∀ g : G, IsPrimeRegular p g → κ (QuotientGroup.mk' Z g) = χ g

end Feit.NavarroSpathLinearRelativeDefectInputR2
