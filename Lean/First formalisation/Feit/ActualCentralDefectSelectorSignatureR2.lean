import Feit.ActualCentralDefectPublishedInputsR2
import Feit.FixedGlobalOrdinaryBlockSupportR2
import Mathlib.Data.Nat.Factorization.Basic

/-!
# General reduction-supported central-defect selector input signature

The group/block/defect conditions and the conclusion below are the general
degree-qualified restriction-selector form of Navarro--Spaeth (2014),
Theorem 5.2(a), equation (5.1), printed pages 725--726. The ordinary-support
premise is the literal same-global-convention reduction/Jordan--Hoelder
predicate, with an actual finite number-field representation affording theta.
Its intended reference interpretation also uses Navarro (1998), Definition
3.1, Theorem 3.3 and Theorem 3.11: reduction constituents lie in the ordinary
block, and the corresponding primitive central idempotent acts as identity.
The same convention, the actual JH counts and the nonzero ordinary dimension
are essential to this interpretation. This is not a claimed Lean bridge.

This composite published-source qualification has been independently reviewed:
Navarro--Spaeth supplies the degree-qualified selector, and Navarro's standard
same-convention characterization identifies the actual reduction-support
premise. No Lean equivalence with an independently constructed ordinary block
partition is asserted here. There is no axiom, instance, inhabitant or
downstream use of the statement. No rationality, normalizer invariance,
character matching or common coefficient-return conclusion is included.
-/

noncomputable section

namespace Feit.ActualCentralDefectSelectorSignatureR2
open ModularBlocks ActualCentralDefectPublishedInputsR2

/-- The literal normalizer of D inside N, viewed inside the ambient group. -/
def lowerNormalizer {E : Type} [Group E] (N D : Subgroup E) : Subgroup E :=
  N ⊓ Subgroup.normalizer (D : Set E)

/-- The ambient central subgroup in Hypothesis 5.1 lies in the actual lower
normalizer, so its subgroup index there is the source's relative index. -/
theorem central_le_lowerNormalizer {E : Type} [Group E]
    (N Z D : Subgroup E) (hZN : Z ≤ N) (hZ : Z ≤ Subgroup.center E) :
    Z ≤ lowerNormalizer N D :=
  le_inf hZN (hZ.trans (Subgroup.center_le_normalizer (D : Set E)))

/-- The literal restriction multiplicity and maximal relative-degree test.
Positive prime-to-p multiplicity makes this an actual constituent. The degree
condition is retained, so smaller-degree odd constituents are not excluded. -/
def RestrictionSelector (p : ℕ) {E : Type} [Group E] [Finite E]
    (N Z D : Subgroup E) (θ : Irr N) (ψ : Irr (lowerNormalizer N D)) : Prop :=
  ordProj[p] ψ.degree = ordProj[p] (Z.subgroupOf (lowerNormalizer N D)).index ∧
  ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧
    characterInnerProduct (ψ : lowerNormalizer N D → ℂ)
      (fun x => θ (Subgroup.inclusion inf_le_left x)) = (m : ℂ)

/-- General restriction-selector input with actual same-convention ordinary
reduction support, source-qualified by NS Theorem 5.2(a) together with
Navarro's ordinary-block/reduction characterization. It has no asserted
inhabitant, and no Lean block-partition identification is asserted. -/
def ReductionSupportedSelectorStatement (p : ℕ) [Fact p.Prime]
    (C : GlobalBrauerResidueConvention p) : Prop :=
  ∀ (E : Type) [Group E] [Finite E] (N : Subgroup E) [N.Normal]
    (Z : Subgroup E) (b : Block C.field N) (B : Block C.field E) (D : Subgroup E)
    (F : IntermediateField ℚ ℂ) [NumberField F] (θ : Irr N),
    Hypothesis51 p N Z b B D →
    C.OrdinarySupportedAt F b θ →
    (∀ d : D, ∀ n : N, θ (conjugationAction N d.val n) = θ n) →
    ∃! ψ : Irr (lowerNormalizer N D), RestrictionSelector p N Z D θ ψ

end Feit.ActualCentralDefectSelectorSignatureR2
