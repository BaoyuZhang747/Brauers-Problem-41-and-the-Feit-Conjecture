import Feit.OddDOriginalOrthogonalTraceR58
import Feit.LinearCharacters

/-! The SAME arbitrary nontrivial prime additive character in the original
odd-D trace formula. No equality with the fixed exponential character is used.
The actual orthogonal trace and finite-field trace are already surjective;
the given prime character has image order p, so the retained linear-character
field theorem gives the prescribed theta's value field.

The actual Spin/radical/Frobenius/rational-basis identification and properness
remain separate original application obligations. This is a value-field
statement, not a rational-realization statement. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalPrescribedPrimeThetaR58

variable (p : ℕ) [Fact p.Prime]

/-- Exactly the given additive character, with its nonzero values in units. -/
def primeLine (psi : AddChar (ZMod p) ℂ) : Multiplicative (ZMod p) →* ℂˣ :=
  psi.toMonoidHom.toHomUnits

/-- Nontriviality of the GIVEN prime character determines its image order. -/
theorem primeLine_imageOrder (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1) :
    Nat.card (primeLine p psi).range = p := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hd := Subgroup.card_range_dvd (primeLine p psi)
  rw [hcard] at hd
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hd with h | h
  · exfalso
    apply hpsi
    have ht : primeLine p psi = 1 :=
      MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)
    apply AddChar.ext
    intro x
    have he := congrArg (fun f : Multiplicative (ZMod p) →* ℂˣ =>
      (f (Multiplicative.ofAdd x) : ℂ)) ht
    change psi x = (1 : ℂ) at he
    exact he
  · exact h

open OddDOriginalOrthogonalOddChainsR58 OddDOriginalOrthogonalTraceR58
open CenteredJordanSumR2 AllCharacteristicCayleyR2

variable {S F : Type*} [Fintype S] [DecidableEq S] [Field F] [Finite F]
  [Algebra (ZMod p) F] (lengths : S → ℕ) (a : S → F)

private def primeTrace (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    positiveOrthogonal lengths a ha hodd →* Multiplicative (ZMod p) :=
  (Algebra.trace (ZMod p) F).toAddMonoidHom.toMultiplicative.comp
    (traceHom lengths a ha hodd)

private theorem primeTrace_surjective (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0)
    (s : S) (hs : 2 ≤ lengths s) :
    Function.Surjective (primeTrace p lengths a ha hodd) := by
  intro z
  obtain ⟨y, hy⟩ := FiniteAdditiveCharacterFieldR2.trace_surjective p F z.toAdd
  obtain ⟨u, hu⟩ := traceHom_surjective lengths a ha hodd htwo s hs
    (Multiplicative.ofAdd y)
  refine ⟨u, ?_⟩
  apply Multiplicative.toAdd.injective
  change Algebra.trace (ZMod p) F (traceHom lengths a ha hodd u).toAdd = z.toAdd
  rw [hu]
  exact hy

/-- The prescribed psi_p composed with the SAME actual orthogonal trace. -/
def theta (psi : AddChar (ZMod p) ℂ) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) :
    positiveOrthogonal lengths a ha hodd →* ℂˣ :=
  (primeLine p psi).comp (primeTrace p lengths a ha hodd)

/-- Literal manuscript forward Cayley formula, with its GIVEN psi_p. -/
theorem theta_apply (psi : AddChar (ZMod p) ℂ) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0)
    (u : positiveOrthogonal lengths a ha hodd) :
    (theta p lengths a psi ha hodd u : ℂ) = psi
      (Algebra.trace (ZMod p) F (Matrix.trace
        (shiftOperator lengths F * cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val))) := by
  change psi (Algebra.trace (ZMod p) F (traceHom lengths a ha hodd u).toAdd) = _
  rw [traceHom_cayley lengths a ha hodd htwo u]

/-- No prime-character normalization or field/image outcome is assumed. -/
theorem theta_field (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (s : S) (hs : 2 ≤ lengths s) :
    characterField (fun u => (theta p lengths a psi ha hodd u : ℂ)) =
      cyclotomicField p := by
  change characterField ((fun z : Multiplicative (ZMod p) =>
    (primeLine p psi z : ℂ)) ∘ primeTrace p lengths a ha hodd) = _
  rw [characterField_comp_eq_of_surjective _ _
    (primeTrace_surjective p lengths a ha hodd htwo s hs),
    linearCharacter_field_eq_cyclotomic, primeLine_imageOrder p psi hpsi]

end Feit.OddDOriginalPrescribedPrimeThetaR58
