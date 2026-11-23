import Feit.HeisenbergProjectorNormalizationR4
import Feit.EmbeddedHeisenbergInductionR3
import Feit.SourceSelectorSubspaceR2

/-!
# Original Heisenberg projectors through actual injective inclusions

This retains the raw U1, its normal U2, original theta and actual embedding.
The eta-isotypic projector and the previously constructed lower irreducible
beta have the exact U2 normalization, with no supplied value formula.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement

namespace Feit.EmbeddedHeisenbergProjectorR4
open EmbeddedHeisenbergInductionR3 IsotypicStabilizerTraceR2

variable {U A V : Type} [Group U] [Finite U] [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V]
  (j : U →* A) (hj : Function.Injective j) (N : Subgroup U) [N.Normal]
  (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

local notation "η" => FiniteHeisenbergCharacterR2.character N θ hinv hcomm hradical
local notation "ηj" => imageEta j hj N θ hinv hcomm hradical
local instance : Fintype U := Fintype.ofFinite U
local instance : Fintype N := Fintype.ofFinite N
local instance : Fintype j.range := Fintype.ofFinite _

theorem weighted_sum {W : Type*} [AddCommGroup W] [Module ℂ W] (f : A → W) :
    ∑ a : j.range, ηj a⁻¹ • f a.val = ∑ u : U, η u⁻¹ • f (j u) := by
  symm
  refine Fintype.sum_equiv (upperEquiv j hj).toEquiv _ _ ?_
  intro u
  change η u⁻¹ • f (j u) = ηj (upperEquiv j hj u)⁻¹ • f (j u)
  rw [← map_inv, imageEta_original]

/-- Literal equality of endomorphisms on the original ambient module. -/
theorem projector_eq (ρ : Representation ℂ A V) :
    projector ρ j.range ηj =
      (Nat.card N : ℂ)⁻¹ • ∑ n : N, (θ n⁻¹ : ℂ) • ρ (j n.val) := by
  unfold projector IsotypicCharacterProjectorR2.operator
  have he : (ηj).realization.representation.character = (ηj : j.range → ℂ) :=
    (ηj).realization_character
  rw [he, Irr.apply_one, imageEta_degree]
  change (((η).degree : ℂ) / (Nat.card j.range : ℂ)) •
    (∑ a : j.range, ηj a⁻¹ • ρ a.val) = _
  rw [weighted_sum j hj N θ hinv hcomm hradical ρ,
    ← Nat.card_congr (upperEquiv j hj).toEquiv]
  exact HeisenbergProjectorNormalizationR4.normalized_weighted_sum
    N θ hinv hcomm hradical (fun u => ρ (j u))

variable [FiniteDimensional ℂ V]

/-- The actual isotypic stabilizer character, on the original V. -/
theorem character_formula (ρ : Representation ℂ A V) (y : stabilizer j.range ηj) :
    (representation ρ j.range ηj).character y =
      (Nat.card N : ℂ)⁻¹ *
        ∑ n : N, (θ n⁻¹ : ℂ) * ρ.character (inclusion j.range ηj y * j n.val) := by
  rw [IsotypicStabilizerTraceR2.character_formula, Irr.apply_one, imageEta_degree]
  have he := weighted_sum j hj N θ hinv hcomm hradical
    (fun a => ρ.character (inclusion j.range ηj y * a))
  simp only [smul_eq_mul] at he
  rw [he, ← Nat.card_congr (upperEquiv j hj).toEquiv]
  exact HeisenbergProjectorNormalizationR4.normalized_weighted_sum
    N θ hinv hcomm hradical (fun u => ρ.character (inclusion j.range ηj y * j u))

/-- Multiplicity one identifies the same constructed beta, so this equality
uses an actual irreducible lower character rather than a desired value record. -/
theorem beta_formula (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (ηj : j.range → ℂ) (ρ.character ∘ j.range.subtype) = 1)
    (m : SelectorStabilizerGeometryR2.originalLower j.range ηj) :
    SourceSelectorCoverR2.beta ρ j.range ηj hmult m =
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, (θ n⁻¹ : ℂ) * ρ.character (m.val * j n.val) := by
  rw [SourceSelectorCoverR2.beta_apply]
  let y := (SourceSelectorCoverR2.stabilizerEquivOriginal j.range ηj).symm m
  have hy : inclusion j.range ηj y = m.val :=
    congrArg Subtype.val ((SourceSelectorCoverR2.stabilizerEquivOriginal j.range ηj).apply_symm_apply m)
  change (representation ρ j.range ηj).character y = _
  rw [character_formula j hj N θ hinv hcomm hradical ρ y, hy]

end Feit.EmbeddedHeisenbergProjectorR4
