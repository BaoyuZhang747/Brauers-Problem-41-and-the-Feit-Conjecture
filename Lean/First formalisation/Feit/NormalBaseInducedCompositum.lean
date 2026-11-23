import Feit.NormalBaseCompositum
import Feit.CentralInertiaInduction

/-!
# The induced field compositum with constructed irreducible characters

The concrete central-subgroup and inertia hypotheses construct the actual
ordinary induced characters. The induced field equality then follows from
the checked paired matrix-return argument, without an induced-realization
or induced-irreducibility premise.
-/

noncomputable section

namespace Feit

/-- Actual central constituent and inertia data used to construct induction.
Every field is subgroup, character, intertwiner, or literal conjugation data. -/
structure CentralInductionData {G : Type*} [Group G]
    (H : Subgroup G) (χ : OrdinaryIrreducibleCharacter H) where
  centralSubgroup : Subgroup G
  normal : centralSubgroup.Normal
  le : centralSubgroup ≤ H
  constituent : OrdinaryIrreducibleCharacter centralSubgroup
  central : ∀ c : centralSubgroup, Subgroup.inclusion le c ∈ Subgroup.center H
  above : ∃ f : Representation.IntertwiningMap constituent.representation
    (χ.representation.comp (Subgroup.inclusion le)), f ≠ 0
  inertia : ∀ x : G,
    (∀ c : centralSubgroup,
      constituent.character (@NormalInductionCriterion.normalConjugation G _
        centralSubgroup normal x c) = constituent.character c) → x ∈ H

namespace CentralInductionData

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G} [H.Normal]
  {χ : OrdinaryIrreducibleCharacter H} (d : CentralInductionData H χ)

/-- The actual ordinary irreducible supplied by the central inertia data. -/
def induced : OrdinaryIrreducibleCharacter G := by
  letI : Fintype G := Fintype.ofFinite G
  letI : d.centralSubgroup.Normal := d.normal
  exact ordinaryInducedOfCentralAbove H d.centralSubgroup d.le d.central
    χ d.constituent d.above d.inertia

theorem induced_character : d.induced.character = inducedCharacterFunction H χ.character := by
  let : Fintype G := Fintype.ofFinite G
  let : d.centralSubgroup.Normal := d.normal
  unfold induced
  exact ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _

end CentralInductionData

namespace NormalBaseCompositum

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum Feit.MixedTensorFixedness

universe u

variable {A D Z Q N M ι ν κ : Type u}
  [Group A] [Finite A] [Group D] [Finite D] [Group Z] [Group Q]
  [Monoid N] [Group M] [Finite M]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype ν] [DecidableEq ν] [Nonempty ν]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {V : Subgroup A} [V.Normal] {U : Subgroup D} [U.Normal]
  {f : Q → Q → cyclotomicClosureˣ} {B : Q → (Matrix κ κ cyclotomicClosure)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure))}

/-- The induced compositum with actual induced characters constructed from
central inertia data. The remaining return hypotheses are literal matrix
identities for the supplied tensor systems, not field equality assumptions. -/
theorem central_induced_field_compositum
    (S : QuotientTensorSystem closureInclusion f B hB V N ι)
    (T : QuotientTensorSystem closureInclusion f B hB U M ν)
    (C : InducingCharacters S T) (F : ConjugationFamily S T Z) (hB1 : B 1 = 1)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure C.normal.field σ → Nonempty (PairedReturn S T σ.toRingEquiv))
    (upperData : CentralInductionData V C.upper)
    (lowerData : CentralInductionData U C.lower) :
    lowerData.induced.field = C.normal.field ⊔ upperData.induced.field :=
  induced_field_compositum S T C F hB1 returns upperData.induced lowerData.induced
    upperData.induced_character lowerData.induced_character

end NormalBaseCompositum
end Feit
