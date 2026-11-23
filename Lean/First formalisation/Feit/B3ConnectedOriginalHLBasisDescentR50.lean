import Feit.B3LinearOriginalHLBasisDescentR49

/-! Descend the SAME original full complex HL basis for an arbitrary finite
word set. The retained natural commutant comparison is reused unchanged.
This removes the earlier twelve-word specialization, so the connected B3
sixteen-word basis can be obtained from its published complex basis and
literal coefficient averages. No rational spanning or basis is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalHLBasisDescentR50
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalInducedResponseR48 B3LinearOriginalHLBasisDescentR49

variable {G W : Type*} [Group G] [Fintype G] [Fintype W] [Nonempty W]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

variable
  (words : W → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (bC : Module.Basis W ℂ (IntertwiningMap (original B beta) (original B beta)))
  (hwords : ∀ w, comparison B beta hbeta K (1 ⊗ₜ[K] words w)=bC w)

include hwords in
theorem original_linearIndependent : LinearIndependent K words := by
  have hc : LinearIndependent ℂ (fun w => (1 : ℂ) ⊗ₜ[K] words w) := by
    apply LinearIndependent.of_comp (comparison B beta hbeta K).toLinearMap
    have he : (comparison B beta hbeta K).toLinearMap ∘
        (fun w => (1 : ℂ) ⊗ₜ[K] words w)=bC := funext hwords
    rw [he]
    exact bC.linearIndependent
  exact LinearIndependent.of_comp (TensorProduct.mk K ℂ _ 1) (hc.restrict_scalars' K)

include bC in
theorem original_card_eq_finrank :
    Fintype.card W=Module.finrank K (IntertwiningMap
      (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) := by
  calc
    Fintype.card W=Module.finrank ℂ (IntertwiningMap (original B beta) (original B beta)) :=
      (Module.finrank_eq_card_basis bC).symm
    _=Module.finrank ℂ (ℂ ⊗[K] IntertwiningMap
        (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :=
      (comparison B beta hbeta K).toLinearEquiv.finrank_eq.symm
    _=Module.finrank K (IntertwiningMap
        (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :=
      Module.finrank_baseChange

def originalBasis : Module.Basis W K (IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (original_linearIndependent B beta hbeta K words bC hwords)
    (original_card_eq_finrank B beta hbeta K bC)

@[simp] theorem originalBasis_apply (w : W) :
    originalBasis B beta hbeta K words bC hwords w=words w := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (original_linearIndependent B beta hbeta K words bC hwords)
    (original_card_eq_finrank B beta hbeta K bC)) w

include hwords in
theorem original_span : Submodule.span K (Set.range words)=⊤ := by
  have hb := (originalBasis B beta hbeta K words bC hwords).span_eq
  have he : (⇑(originalBasis B beta hbeta K words bC hwords) :
      W → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))=
      words := funext (originalBasis_apply B beta hbeta K words bC hwords)
  rw [he] at hb
  exact hb

set_option pp.maxSteps 20000 in
#check originalBasis
set_option pp.maxSteps 20000 in
#check original_span
end Feit.B3ConnectedOriginalHLBasisDescentR50
