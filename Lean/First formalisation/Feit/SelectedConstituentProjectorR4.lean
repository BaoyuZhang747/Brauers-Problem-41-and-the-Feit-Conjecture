import Feit.IsotypicConstituentProjectorR4
import Feit.EmbeddedCoprimeProjectorR4

/-!
# The selected constituent's beta uses the actual ambient character

An actual lying-above relation supplies a nonzero constituent intertwiner.
Multiplicity one in both restrictions identifies their literal projector
ranges. Thus the beta constructed from chi has an average involving Xi,
the same ambient character lying above chi. This is the explicit rho/chi
bridge needed in the semisimple-projector argument. It does not construct
the source-labelled characters, the chosen semisimple element, or their
multiplicity hypotheses.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement
set_option backward.isDefEq.respectTransparency false

namespace Feit.SelectedConstituentProjectorR4
open Representation EmbeddedHeisenbergInductionR3

variable {U A B : Type} [Group U] [Finite U] [Group A] [Finite A] [Group B]
    (j : U →* A) (hj : Function.Injective j) (N : Subgroup U) [N.Normal]
    (θ : N →* ℂˣ)
    (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
    (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
    (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)
    (q : A →* B) (χ : Irr A) (Ξ : Irr B)

local notation "ηj" => imageEta j hj N θ hinv hcomm hradical
local notation "D" => ambientNormal j hj N
local notation "ϑ" => ambientTheta j hj N θ
local instance : Fintype N := Fintype.ofFinite N
local instance : Fintype D := Fintype.ofFinite D
local instance : Fintype j.range := Fintype.ofFinite _

variable
    (hχ : characterInnerProduct (imageEta j hj N θ hinv hcomm hradical : j.range → ℂ)
      (χ.realization.representation.character ∘ j.range.subtype) = 1)
    (hΞ : characterInnerProduct (imageEta j hj N θ hinv hcomm hradical : j.range → ℂ)
      (Representation.character (Ξ.realization.representation.comp q) ∘ j.range.subtype) = 1)
    (hAbove : Irr.LiesAbove q χ Ξ)

include hχ hΞ hAbove

/-- The equality is derived from the actual nonzero constituent map. -/
theorem beta_eq :
    SourceSelectorCoverR2.beta χ.realization.representation j.range ηj hχ =
      SourceSelectorCoverR2.beta (Ξ.realization.representation.comp q) j.range ηj hΞ := by
  let : IsIrreducible χ.realization.representation := χ.realization.irreducible
  obtain ⟨f, hf⟩ := (Irr.liesAbove_iff_nonzero_intertwiner q χ Ξ).mp hAbove
  exact IsotypicConstituentProjectorR4.beta_eq_of_nonzero
    χ.realization.representation (Ξ.realization.representation.comp q) j.range ηj f hf hχ hΞ

/-- No substitution of an unrelated ambient character occurs in the average. -/
theorem beta_ambient_formula (m : SelectorStabilizerGeometryR2.originalLower j.range ηj) :
    SourceSelectorCoverR2.beta χ.realization.representation j.range ηj hχ m =
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, (θ n⁻¹ : ℂ) * Ξ (q (m.val * j n.val)) := by
  rw [beta_eq j hj N θ hinv hcomm hradical q χ Ξ hχ hΞ hAbove]
  have h := EmbeddedHeisenbergProjectorR4.beta_formula j hj N θ hinv hcomm hradical
    (Ξ.realization.representation.comp q) hΞ m
  have hval : Representation.character (Ξ.realization.representation.comp q) = (Ξ : B → ℂ) ∘ q := by
    change Ξ.realization.representation.character ∘ q = _
    exact congrArg (fun f : B → ℂ => f ∘ q)
      (show Ξ.realization.representation.character = (Ξ : B → ℂ) from Ξ.realization_character)
  simpa only [hval, Function.comp_apply] using h

/-- The same original beta, with a proved centralizer slice and the reviewed
general complement input visibly retained. -/
theorem beta_centralizer_formula (input : ComplementConjugacyInputR3.PublishedInput)
    (m : SelectorStabilizerGeometryR2.originalLower j.range ηj)
    (z : Subgroup.normalizer (D : Set A)) (hz : z.val = m.val)
    (hθz : ∀ d : D, ϑ ((ambientNormal j hj N).normalizerMonoidHom z d) = ϑ d)
    (hcop : (Nat.card D).Coprime (orderOf z.val)) :
    SourceSelectorCoverR2.beta χ.realization.representation j.range ηj hχ m =
      (Nat.card (CoprimeWeightedCosetAverageR3.centralizer D z) : ℂ)⁻¹ *
        ∑ v : CoprimeWeightedCosetAverageR3.centralizer D z,
          (ϑ v.val⁻¹ : ℂ) * Ξ (q (z.val * v.val.val)) := by
  rw [beta_eq j hj N θ hinv hcomm hradical q χ Ξ hχ hΞ hAbove]
  have h := EmbeddedCoprimeProjectorR4.beta_centralizer_formula j hj N θ hinv hcomm hradical
    input (Ξ.realization.representation.comp q) hΞ m z hz hθz hcop
  have hval : Representation.character (Ξ.realization.representation.comp q) = (Ξ : B → ℂ) ∘ q := by
    change Ξ.realization.representation.character ∘ q = _
    exact congrArg (fun f : B → ℂ => f ∘ q)
      (show Ξ.realization.representation.character = (Ξ : B → ℂ) from Ξ.realization_character)
  simpa only [hval, Function.comp_apply] using h

end Feit.SelectedConstituentProjectorR4
