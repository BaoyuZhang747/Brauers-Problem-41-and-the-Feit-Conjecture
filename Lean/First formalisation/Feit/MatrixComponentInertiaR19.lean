import Feit.MatrixComponentCharacterProjectorR19
import Feit.IsotypicSubspaceTransportR2

/-! A nonzero map from the actual ordinary constituent selects its unique
full matrix block. Original character-preserving conjugating units, and the
actual character stabilizer in the ambient normalizer, fix that same block.
No block-stability or projector-equality hypothesis is supplied. -/
noncomputable section
namespace Feit.MatrixComponentInertiaR19
open Representation StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open MatrixProductConstituentEnumerationR2 RepresentationIdempotentCornerR2
open MatrixComponentRangeR14 MatrixComponentCharacterProjectorR19
open IsotypicStabilizerTraceR2 IsotypicSubspaceTransportR2

variable {A V ι : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
  (φ : MatrixProduct (K := ℂ) n ≃ₐ[ℂ]
    IntertwiningMap (ρ.comp U.subtype) (ρ.comp U.subtype))
  (j₀ : ∀ i, n i)

local instance : Fintype U := Fintype.ofFinite U

/-- The actual constituent determines one full block, and inertia fixes it.
The two fixedness clauses retain the original unit and the original ambient
group action respectively. -/
theorem existsUnique_fixed_component
    (f : IntertwiningMap η.realization.representation (ρ.comp U.subtype)) (hf : f ≠ 0) :
    ∃! k, Nonempty (Representation.Equiv η.realization.representation
        (rangeRepresentation (ρ.comp U.subtype)
          (imageIdempotent n (ρ.comp U.subtype) φ k (j₀ k)))) ∧
      (∀ (a : MulAut U) (T : (Module.End ℂ V)ˣ),
        (∀ u : U, η (a u) = η u) →
        (∀ u : U, (T : Module.End ℂ V) * ρ u * ↑T⁻¹ = ρ (a u)) →
        Commute T.val (component n (ρ.comp U.subtype) φ k 1).toLinearMap) ∧
      ∀ y : stabilizer U η,
        Commute (ρ (inclusion U η y))
          (component n (ρ.comp U.subtype) φ k 1).toLinearMap := by
  letI : IsIrreducible η.realization.representation := η.realization.irreducible
  obtain ⟨k, hk, hunique⟩ := existsUnique_equivalent_range n (ρ.comp U.subtype) φ j₀
    η.realization.representation f hf
  have hp : projector ρ U η = (component n (ρ.comp U.subtype) φ k 1).toLinearMap :=
    character_operator_eq_component n (ρ.comp U.subtype) φ j₀
      η.realization.representation k hk
  refine ⟨k, ⟨hk, ?_, ?_⟩, ?_⟩
  · intro a T hη hT
    change T.val.comp (component n (ρ.comp U.subtype) φ k 1).toLinearMap =
      (component n (ρ.comp U.subtype) φ k 1).toLinearMap.comp T.val
    rw [← hp]
    exact unit_projector_commutes ρ U η a T hη hT
  · intro y
    change (ρ (inclusion U η y)).comp
        (component n (ρ.comp U.subtype) φ k 1).toLinearMap =
      (component n (ρ.comp U.subtype) φ k 1).toLinearMap.comp
        (ρ (inclusion U η y))
    rw [← hp]
    exact projector_commutes ρ U η y
  · intro k' hk'
    exact hunique k' hk'.1

end Feit.MatrixComponentInertiaR19
