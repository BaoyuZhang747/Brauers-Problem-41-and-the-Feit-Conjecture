import Feit.MatrixComponentCharacterProjectorR19

/-! On the original group representation, character inertia fixes its unique
full matrix block. The weighted character sum is reindexed by the actual
group automorphism; no ambient extension or restriction equality is supplied. -/
noncomputable section
open scoped BigOperators
namespace Feit.MatrixComponentAutomorphismInertiaR19
open Representation StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open MatrixProductConstituentEnumerationR2 RepresentationIdempotentCornerR2
open MatrixComponentRangeR14 MatrixComponentCharacterProjectorR19
open IsotypicCharacterProjectorR2

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (η : Irr G)

/-- The original conjugating unit commutes with the literal weighted sum. -/
theorem unit_operator_commutes (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hη : ∀ g : G, η (a g) = η g)
    (hT : ∀ g : G, T.val * ρ g * T.inv = ρ (a g)) :
    Commute T.val (operator η.realization.representation ρ) := by
  classical
  have ht (g : G) : T.val * ρ g = ρ (a g) * T.val := by
    have h := congrArg (fun E : Module.End ℂ V => E * T.val) (hT g)
    simpa only [mul_assoc, T.inv_val, mul_one] using h
  have hχ : η.realization.representation.character = (η : G → ℂ) :=
    η.realization_character
  change T.val * operator η.realization.representation ρ =
    operator η.realization.representation ρ * T.val
  unfold operator
  simp only [hχ, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv a.toEquiv _ _ ?_
  intro g
  have hc : η g⁻¹ = η (a g)⁻¹ := by rw [← map_inv, hη]
  change η g⁻¹ • (T.val * ρ g) = η (a g)⁻¹ • (ρ (a g) * T.val)
  rw [ht, hc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (φ : MatrixProduct (K := ℂ) n ≃ₐ[ℂ] IntertwiningMap ρ ρ)
  (j₀ : ∀ i, n i)

/-- The same ordinary constituent selects the unique full block fixed by every
actual character-preserving automorphism operator on the original carrier. -/
theorem existsUnique_fixed_component
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0) :
    ∃! k, Nonempty (Representation.Equiv η.realization.representation
        (rangeRepresentation ρ (imageIdempotent n ρ φ k (j₀ k)))) ∧
      ∀ (a : MulAut G) (T : (Module.End ℂ V)ˣ),
        (∀ g : G, η (a g) = η g) →
        (∀ g : G, T.val * ρ g * T.inv = ρ (a g)) →
        Commute T.val (component n ρ φ k 1).toLinearMap := by
  letI : IsIrreducible η.realization.representation := η.realization.irreducible
  obtain ⟨k, hk, hunique⟩ := existsUnique_equivalent_range n ρ φ j₀
    η.realization.representation f hf
  have hp : operator η.realization.representation ρ =
      (component n ρ φ k 1).toLinearMap :=
    character_operator_eq_component n ρ φ j₀ η.realization.representation k hk
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · intro a T hη hT
    rw [← hp]
    exact unit_operator_commutes ρ η a T hη hT
  · intro k' hk'
    exact hunique k' hk'.1

end Feit.MatrixComponentAutomorphismInertiaR19
