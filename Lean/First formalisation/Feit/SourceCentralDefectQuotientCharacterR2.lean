import Feit.NavarroSpathLinearRelativeDefectInputR2
import Feit.FaithfulOrderTwoCentralCharacterR2

/-! The exact initial Navarro--Späth step in `fin:central-two-defect`.
The actual central line, its constituent relation, its invariance and its
relative degree condition are derived from the original rho. Applying the
explicit general published input supplies an actual quotient character with
the same two-regular values. No block identification or block defect follows
from this module, and no inhabitant of the published input is asserted. -/

noncomputable section
namespace Feit.SourceCentralDefectQuotientCharacterR2

open NavarroSpathLinearRelativeDefectInputR2

universe u
variable {G : Type u} [Group G]
  (ρ : OrdinaryIrreducibleCharacter G)

local notation "ν" => FaithfulOrderTwoCentralCharacterR2.character ρ

/-- The constructed central character is invariant under actual ambient
conjugation because each element of the center is fixed pointwise. -/
theorem central_character_invariant (g : G) (z : Subgroup.center G) :
    ν (conjugationAction (Subgroup.center G) g z) = ν z := by
  apply congrArg (ν : Subgroup.center G → ℂ)
  apply Subtype.ext
  change g * z.val * g⁻¹ = z.val
  rw [Subgroup.mem_center_iff.mp z.property g, mul_inv_cancel_right]

variable [Finite G]

/-- Every genuine character-triple hypothesis used by the general published
input is proved for the original faithful rho and its actual central line. -/
theorem source_character_triple
    (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2)
    (hdegree : primePart 2 ρ.degree = primePart 2 (Subgroup.center G).index) :
    IsPGroup 2 (Subgroup.center G) ∧
      Irr.degree ν = 1 ∧
      FaithfulOrderTwoCentralCharacterR2.line ρ ≠ 1 ∧
      (∀ (g : G) (z : Subgroup.center G),
        ν (conjugationAction (Subgroup.center G) g z) = ν z) ∧
      Irr.LiesAbove (Subgroup.center G).subtype ν (Irr.ofOrdinary ρ) ∧
      RelativeDefectZero 2 (Subgroup.center G) ν (Irr.ofOrdinary ρ) := by
  refine ⟨IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hZ),
    FaithfulOrderTwoCentralCharacterR2.character_degree ρ,
    FaithfulOrderTwoCentralCharacterR2.line_ne_one ρ hfaithful hZ,
    central_character_invariant ρ,
    FaithfulOrderTwoCentralCharacterR2.liesAbove ρ, ?_⟩
  apply (relativeDefectZero_iff_of_linear 2 (Subgroup.center G) ν (Irr.ofOrdinary ρ)
    (FaithfulOrderTwoCentralCharacterR2.character_degree ρ)).mpr
  simpa only [Irr.degree_ofOrdinary, quotient_card_eq_index] using hdegree

omit [Finite G] in
/-- The source degree condition, read as an equality of the actual
factorization exponents, is equivalent to its literal two-part formulation. -/
theorem source_degree_iff_factorization :
    primePart 2 ρ.degree = primePart 2 (Subgroup.center G).index ↔
      ρ.degree.factorization 2 = (Subgroup.center G).index.factorization 2 :=
  primePart_eq_iff_factorization_eq 2 ρ.degree (Subgroup.center G).index Nat.prime_two

/-- Conditional only on the general published NS5.6 linear-character
corollary, the same original rho has a quotient defect-zero character with
equal two-regular values. Rationality and perfectness are not needed here. -/
theorem exists_quotient_character
    (hNS : LinearRelativeDefectZeroInput.{u})
    (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2)
    (hdegree : primePart 2 ρ.degree = primePart 2 (Subgroup.center G).index) :
    ∃ κ : Irr (G ⧸ Subgroup.center G), DefectZero 2 κ ∧
      ∀ g : G, IsPrimeRegular 2 g →
        κ (QuotientGroup.mk' (Subgroup.center G) g) = ρ.character g := by
  obtain ⟨hgroup, hlinear, _hnontrivial, hinv, habove, hrelative⟩ :=
    source_character_triple ρ hfaithful hZ hdegree
  exact hNS 2 Nat.prime_two G (Subgroup.center G) hgroup ν hlinear hinv
    (Irr.ofOrdinary ρ) habove hrelative

/-- The source's phrase "elements of odd order" uses precisely the same
two-regular condition as the general published value formula. -/
theorem exists_quotient_character_odd_order
    (hNS : LinearRelativeDefectZeroInput.{u})
    (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2)
    (hdegree : primePart 2 ρ.degree = primePart 2 (Subgroup.center G).index) :
    ∃ κ : Irr (G ⧸ Subgroup.center G), DefectZero 2 κ ∧
      ∀ g : G, Odd (orderOf g) →
        κ (QuotientGroup.mk' (Subgroup.center G) g) = ρ.character g := by
  obtain ⟨κ, hκ, hvalues⟩ := exists_quotient_character ρ hNS hfaithful hZ hdegree
  refine ⟨κ, hκ, fun g hg => hvalues g ?_⟩
  exact hg.coprime_two_right

end Feit.SourceCentralDefectQuotientCharacterR2
