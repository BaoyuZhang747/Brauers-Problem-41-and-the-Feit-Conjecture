import Feit.HeckePrescribedSplittingInputR28

/-! The finite-order deduction needed in the non-toral E8 split-prime HC
branch. The same actual relative Coxeter group embeds into the stabilizer
of its unipotent support, of published type F4, G2 or A1. A putative E7/E8
component injects by the standard Coxeter component-subgroup theorem, on
its SAME simple generators. The published orders then contradict injection.
The component-subgroup theorem and Weyl orders are precise established
background inputs; this file does not rebuild Coxeter parabolic theory.
The original stabilizer embedding and type identification remain source
applications. G2 parameter parity is separate and is not inferred here.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8SplitPrimeRelativeTypesR48
open HeckePrescribedSplittingInputR28

/-- Exact standard component inclusions, retaining their simple generators.
This is an explicit background predicate, with no asserted inhabitant. -/
def ComponentSubgroupInput {S W : Type*} [Group W]
    {M : CoxeterMatrix S} (cs : CoxeterSystem M W) : Prop :=
  (∀ e : Fin 7 ↪ S, ComponentEmbedding (M := M) CoxeterMatrix.E₇ e →
    ∃ f : CoxeterMatrix.E₇.Group →* W,
      Function.Injective f ∧ ∀ i, f (CoxeterMatrix.E₇.simple i) = cs.simple (e i)) ∧
  (∀ e : Fin 8 ↪ S, ComponentEmbedding (M := M) CoxeterMatrix.E₈ e →
    ∃ f : CoxeterMatrix.E₈.Group →* W,
      Function.Injective f ∧ ∀ i, f (CoxeterMatrix.E₈.simple i) = cs.simple (e i))

/-- The SAME actual relative matrix has no E7/E8 component. Only finite
injection/cardinality reasoning is new; no component exclusion is an input. -/
theorem original_no_exceptional_components
    {S W V : Type*} [Group W] [Group V] [Finite V]
    {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (componentInput : ComponentSubgroupInput cs)
    (embedding : W →* V) (hembedding : Function.Injective embedding)
    (hrelativeOrder : Nat.card V = 1152 ∨ Nat.card V = 12 ∨ Nat.card V = 2)
    (hE7 : Nat.card CoxeterMatrix.E₇.Group = 2903040)
    (hE8 : Nat.card CoxeterMatrix.E₈.Group = 696729600) :
    NoExceptionalComponents M := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨f, hf, _⟩ := componentInput.1 e he
    have hcard := Nat.card_le_card_of_injective
      (fun x => embedding (f x)) (hembedding.comp hf)
    rw [hE7] at hcard
    rcases hrelativeOrder with h | h | h <;> omega
  · rintro ⟨e, he⟩
    obtain ⟨f, hf, _⟩ := componentInput.2 e he
    have hcard := Nat.card_le_card_of_injective
      (fun x => embedding (f x)) (hembedding.comp hf)
    rw [hE8] at hcard
    rcases hrelativeOrder with h | h | h <;> omega

#check ComponentSubgroupInput
#check original_no_exceptional_components
end Feit.E8SplitPrimeRelativeTypesR48
