import Feit.EmbeddedHeisenbergProjectorR4
import Feit.CoprimeCentralizerSliceR4

/-!
# The actual embedded lower character as a coprime centralizer average

The exact eta projector, its U2 normalization and the original lower beta
are proved constructions. Coprime slice existence is now derived from the
reviewed universal complement-conjugacy input, visibly retained below. No
centralizer slice, value formula, sign, or character-field conclusion is a
premise. The normalizer element and actual theta invariance remain explicit
group data for later source-element specialization.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement

namespace Feit.EmbeddedCoprimeProjectorR4
open EmbeddedHeisenbergInductionR3 IsotypicStabilizerTraceR2

variable {U A V : Type} [Group U] [Finite U] [Group A] [Finite A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (j : U →* A) (hj : Function.Injective j) (N : Subgroup U) [N.Normal]
    (θ : N →* ℂˣ)
    (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
    (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
    (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

local notation "ηj" => imageEta j hj N θ hinv hcomm hradical
local notation "D" => ambientNormal j hj N
local notation "ϑ" => ambientTheta j hj N θ
local instance : Fintype N := Fintype.ofFinite N
local instance : Fintype D := Fintype.ofFinite D
local instance : Fintype j.range := Fintype.ofFinite _

omit [N.Normal] in
theorem normal_sum (f : A → ℂ) :
    ∑ n : N, (θ n⁻¹ : ℂ) * f (j n.val) =
      ∑ d : D, (ϑ d⁻¹ : ℂ) * f d.val := by
  refine Fintype.sum_equiv (ambientEquiv j hj N).toEquiv _ _ ?_
  intro n
  change (θ n⁻¹ : ℂ) * f (j n.val) =
    (ϑ (ambientEquiv j hj N n)⁻¹ : ℂ) * f (ambientEquiv j hj N n).val
  rw [← map_inv, ambientTheta_original, ambientEquiv_val]

theorem beta_centralizer_formula (input : ComplementConjugacyInputR3.PublishedInput)
    (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (ηj : j.range → ℂ) (ρ.character ∘ j.range.subtype) = 1)
    (m : SelectorStabilizerGeometryR2.originalLower j.range ηj)
    (z : Subgroup.normalizer (D : Set A)) (hz : z.val = m.val)
    (hθz : ∀ d : D, ϑ ((ambientNormal j hj N).normalizerMonoidHom z d) = ϑ d)
    (hcop : (Nat.card D).Coprime (orderOf z.val)) :
    SourceSelectorCoverR2.beta ρ j.range ηj hmult m =
      (Nat.card (CoprimeWeightedCosetAverageR3.centralizer D z) : ℂ)⁻¹ *
        ∑ v : CoprimeWeightedCosetAverageR3.centralizer D z,
          (ϑ v.val⁻¹ : ℂ) * ρ.character (z.val * v.val.val) := by
  rw [EmbeddedHeisenbergProjectorR4.beta_formula j hj N θ hinv hcomm hradical ρ hmult m,
    normal_sum j hj N θ (fun a => ρ.character (m.val * a)),
    Nat.card_congr (ambientEquiv j hj N).toEquiv, ← hz]
  exact CoprimeWeightedCosetAverageR3.character_average D z ϑ hθz ρ hcop
    (CoprimeCentralizerSliceR4.slice D z input hcop)

end Feit.EmbeddedCoprimeProjectorR4
