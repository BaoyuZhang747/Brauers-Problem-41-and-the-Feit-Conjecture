import Feit.CenteredScalarCentralizerSLImageR6
import Feit.CenteredScalarCentralizerHeisenbergR6
import Feit.SourceLinearScalarProjectorR5

/-!
The original selected SL constituent's beta at the actual one-string scalar
equals the constructed eta_H degree times its pairing with the unchanged
ambient Xi(z*u). Actual chi, Xi, LiesAbove, both multiplicity-one premises and
the reviewed complement input remain explicit. The pairing is not asserted
nonzero or rational; this does not evaluate the source primitive-root value.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.SourceLinearScalarEtaProjectorR6
open CenteredJordanSumR2 CenteredLinearEmbeddedPairR3
open CenteredLinearScalarElementR5 CenteredScalarCentralizerHeisenbergR6

variable (K : Type) [Field K] [Finite K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S) (hs₀ : 0 < lengths s₀)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (x : Kˣ) (hx : x ^ lengths s₀ = 1) (hxne : x ≠ 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index lengths) K))
  (Ξ : Irr (Matrix (Index lengths) (Index lengths) K)ˣ)
  (hχ : characterInnerProduct (embeddedEta K lengths p : embeddedUpper K lengths → ℂ)
    ((χ : Matrix.SpecialLinearGroup (Index lengths) K → ℂ) ∘ (embeddedUpper K lengths).subtype) = 1)
  (hΞ : characterInnerProduct (embeddedEta K lengths p : embeddedUpper K lengths → ℂ)
    ((Ξ : (Matrix (Index lengths) (Index lengths) K)ˣ → ℂ) ∘
      Matrix.SpecialLinearGroup.toGL ∘ (embeddedUpper K lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ Ξ)

include hs₀ hΞ hAbove in
theorem beta_etaH_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta K lengths p χ hχ
      (lowerElement K lengths s₀ p x hx) =
        ((etaH K lengths s₀ p x hxne).degree : ℂ) *
          characterInnerProduct (etaH K lengths s₀ p x hxne : _ → ℂ)
            (shiftedAmbient K lengths s₀ x Ξ) := by
  have h := (CenteredScalarCentralizerSLImageR6.normalized_average K lengths s₀ x hx p
    (Ξ : _ → ℂ)).symm.trans (ambient_theta_average K lengths s₀ p x hxne Ξ)
  apply (SourceLinearScalarProjectorR5.beta_centralizer_formula K lengths s₀ hs₀ p x hx χ Ξ
    hχ hΞ hAbove input).trans
  convert h using 1
  congr 1
  congr 1
  ext v
  simp

end Feit.SourceLinearScalarEtaProjectorR6
