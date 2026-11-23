import Feit.CenteredUnitaryScalarCoprimeR5
import Feit.SelectedConstituentProjectorR4
import Feit.CenteredUnitaryUnipotentGenerationR3

/-!
The same actual selected SU constituent and ambient GU character in the
source one-string scalar projector.  The groups retain the original signed
Hermitian form, the scalar has actual norm one, and its lower/U2 normalizer,
theta-invariance and coprimality data are derived by the preceding modules.

The actual chi and Xi, their LiesAbove relation and both eta multiplicity-one
conditions remain explicit.  This is not a source-character construction,
centralizer-factor identification, allocation or primitive-root evaluation.
The reviewed general complement-conjugacy input is visibly retained.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Feit.SourceUnitaryScalarProjectorR5
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarElementR5
open CenteredUnitaryScalarCoprimeR5 CenteredUnitaryNoncentralR3
open CenteredUnitaryUnipotentGenerationR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1)

local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Fintype (normalImage F K hquad lengths) := Fintype.ofFinite _

variable (χ : Irr (specialUnitarySubgroup F K hquad lengths))
  (Ξ : Irr (unitarySubgroup F K hquad lengths))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((χ : specialUnitarySubgroup F K hquad lengths → ℂ) ∘
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (hΞ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((Ξ : unitarySubgroup F K hquad lengths → ℂ) ∘
      specialUnitaryInclusion F K hquad lengths ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) χ Ξ)

include hχ hΞ hAbove in
theorem beta_centralizer_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ
      (lowerElement F K hquad lengths s₀ hp x hx p) =
      (Nat.card (CoprimeWeightedCosetAverageR3.centralizer (normalImage F K hquad lengths)
        (normalizerElement F K hquad lengths s₀ hp x hx)) : ℂ)⁻¹ *
        ∑ v : CoprimeWeightedCosetAverageR3.centralizer (normalImage F K hquad lengths)
            (normalizerElement F K hquad lengths s₀ hp x hx),
          (normalCharacter F K hquad lengths p v.val⁻¹ : ℂ) *
            Ξ (specialUnitaryInclusion F K hquad lengths
              (special F K hquad lengths s₀ hp x hx * v.val.val)) := by
  have hΞ' : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
      (Representation.character (Ξ.realization.representation.comp
        (specialUnitaryInclusion F K hquad lengths)) ∘
          (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1 := by
    change characterInnerProduct _
      ((Ξ.realization.representation.character ∘ specialUnitaryInclusion F K hquad lengths) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1
    have hval : Ξ.realization.representation.character =
        (Ξ : unitarySubgroup F K hquad lengths → ℂ) := Ξ.realization_character
    rw [hval]
    exact hΞ
  have h := SelectedConstituentProjectorR4.beta_centralizer_formula
    (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)
    (CenteredUnitaryThetaRadicalR3.theta F K hquad lengths p)
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad lengths)
    (CenteredUnitaryThetaRadicalR3.theta_radical F K hquad lengths p)
    (specialUnitaryInclusion F K hquad lengths) χ Ξ
    (SourceUnitaryStaircaseIsotypicR3.realization_multiplicity F K hquad lengths p χ hχ)
    hΞ' hAbove input (lowerElement F K hquad lengths s₀ hp x hx p)
    (normalizerElement F K hquad lengths s₀ hp x hx) rfl
    (normalCharacter_invariant F K hquad lengths s₀ hp x hx p)
    (normalImage_order_coprime F K hquad lengths s₀ p hp x hx)
  convert h using 1
  congr 1
  congr 1
  apply Finset.sum_congr
  · ext v
    simp
  · intro v _
    rfl

end Feit.SourceUnitaryScalarProjectorR5
