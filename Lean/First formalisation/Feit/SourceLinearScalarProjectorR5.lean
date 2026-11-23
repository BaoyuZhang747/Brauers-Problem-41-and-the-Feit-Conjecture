import Feit.CenteredLinearScalarCoprimeR5
import Feit.SelectedConstituentProjectorR4

/-!
The selected original SL constituent's beta at the literal one-string
scalar is the coprime U2-centralizer average of the same actual ambient
GL character.  The scalar's lower membership, normalizer membership,
theta invariance and coprimality are proved matrix and finite-field facts.

The actual chi, Xi, LiesAbove relation and both multiplicity-one facts
remain explicit.  This does not construct the source-labelled characters,
identify the two matrix centralizer factors, or evaluate the average.
The sole published input is the previously reviewed general complement
conjugacy theorem, visibly retained in the statement.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Feit.SourceLinearScalarProjectorR5
open CenteredJordanSumR2 CenteredLinearEmbeddedPairR3
open CenteredLinearScalarElementR5 CenteredLinearScalarCoprimeR5

variable (K : Type) [Field K] [Finite K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S) (hs₀ : 0 < lengths s₀)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (x : Kˣ) (hx : x ^ lengths s₀ = 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index lengths) K))
  (Ξ : Irr (Matrix (Index lengths) (Index lengths) K)ˣ)
  (hχ : characterInnerProduct (embeddedEta K lengths p : embeddedUpper K lengths → ℂ)
    ((χ : Matrix.SpecialLinearGroup (Index lengths) K → ℂ) ∘ (embeddedUpper K lengths).subtype) = 1)
  (hΞ : characterInnerProduct (embeddedEta K lengths p : embeddedUpper K lengths → ℂ)
    ((Ξ : (Matrix (Index lengths) (Index lengths) K)ˣ → ℂ) ∘
      Matrix.SpecialLinearGroup.toGL ∘ (embeddedUpper K lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ Ξ)

local instance : Fintype (normalImage K lengths) := Fintype.ofFinite _

include hs₀ hχ hΞ hAbove in
theorem beta_centralizer_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta K lengths p χ hχ
      (lowerElement K lengths s₀ p x hx) =
      (Nat.card (CoprimeWeightedCosetAverageR3.centralizer (normalImage K lengths)
        (normalizerElement K lengths s₀ x hx)) : ℂ)⁻¹ *
        ∑ v : CoprimeWeightedCosetAverageR3.centralizer (normalImage K lengths)
            (normalizerElement K lengths s₀ x hx),
          (normalCharacter K lengths p v.val⁻¹ : ℂ) *
            Ξ (Matrix.SpecialLinearGroup.toGL (special K lengths s₀ x hx * v.val.val)) := by
  have hΞ' : characterInnerProduct
      (embeddedEta K lengths p : embeddedUpper K lengths → ℂ)
      (Representation.character (Ξ.realization.representation.comp Matrix.SpecialLinearGroup.toGL) ∘
        (embeddedUpper K lengths).subtype) = 1 := by
    change characterInnerProduct _
      ((Ξ.realization.representation.character ∘ Matrix.SpecialLinearGroup.toGL) ∘
        (embeddedUpper K lengths).subtype) = 1
    have hval : Ξ.realization.representation.character =
        (Ξ : (Matrix (Index lengths) (Index lengths) K)ˣ → ℂ) := Ξ.realization_character
    rw [hval]
    exact hΞ
  have h := SelectedConstituentProjectorR4.beta_centralizer_formula
    (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths)
    (CenteredUnipotentHeisenbergR2.theta K lengths p)
    (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (CenteredUnipotentHeisenbergR2.commutator_mem_normal K lengths)
    (CenteredUnipotentHeisenbergR2.theta_radical K lengths p)
    Matrix.SpecialLinearGroup.toGL χ Ξ
    (SourceLinearStaircaseIsotypicR3.realization_multiplicity K lengths p χ hχ)
    hΞ' hAbove input (lowerElement K lengths s₀ p x hx)
    (normalizerElement K lengths s₀ x hx) rfl
    (normalCharacter_invariant K lengths s₀ p x hx)
    (normalImage_order_coprime K lengths s₀ p hs₀ x hx)
  convert h using 1
  congr 1
  congr 1
  apply Finset.sum_congr
  · ext v
    simp
  · intro v _
    rfl

end Feit.SourceLinearScalarProjectorR5
