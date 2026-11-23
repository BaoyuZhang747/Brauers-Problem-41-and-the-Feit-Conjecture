import Feit.B3LinearOriginalFieldModelComparisonR48
import Feit.RepresentationEndNaturalBaseChangeR18
import Feit.RepresentationEndCongrR18
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Descend the original twelve-word complex commutant basis to the SAME
coefficient-field coinduction. Natural commutant base change and the literal
originalComparison construct the comparison; independence reflects through
it and the known scalar-extension dimension gives spanning. No rational
basis or rational spanning conclusion is an input. The original average/word
calculation supplies the displayed comparison of each of the twelve words. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3LinearOriginalHLBasisDescentR49
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalInducedResponseR48

private theorem independent_of_baseChange_comparison
    {k F M MC idx : Type*} [Field k] [Field F] [Algebra k F]
    [AddCommGroup M] [Module k M] [AddCommGroup MC] [Module F MC]
    (e : F ⊗[k] M ≃ₗ[F] MC) (words : idx → M)
    (b : Module.Basis idx F MC)
    (hwords : ∀ i, e (1 ⊗ₜ[k] words i) = b i) : LinearIndependent k words := by
  have hc : LinearIndependent F (fun i => (1 : F) ⊗ₜ[k] words i) := by
    apply LinearIndependent.of_comp e.toLinearMap
    have he : e.toLinearMap ∘ (fun i => (1 : F) ⊗ₜ[k] words i) = b := funext hwords
    rw [he]
    exact b.linearIndependent
  exact LinearIndependent.of_comp (TensorProduct.mk k F M 1) (hc.restrict_scalars' k)

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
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

local notation "RK" => fieldInduction B beta hbeta K
local notation "RC" => original B beta
local notation "EK" => IntertwiningMap RK RK
local notation "EC" => IntertwiningMap RC RC

/-- The actual full commutant comparison uses the literal coinduced model. -/
def comparison : ℂ ⊗[K] EK ≃ₐ[ℂ] EC :=
  (RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv ℂ RK).trans
    (RepresentationEndCongrR18.endCongr (originalComparison B beta hbeta K))

/-- This identifies the comparison with the operator-conjugation dictionary. -/
theorem comparison_one_tmul_toLinearMap (T : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :
    (comparison B beta hbeta K (1 ⊗ₜ[K] T)).toLinearMap =
      (originalComparison B beta hbeta K).toLinearEquiv.conj (T.toLinearMap.baseChange ℂ) := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (originalComparison B beta hbeta K).surjective v
  change (originalComparison B beta hbeta K)
    ((RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv ℂ RK
      (1 ⊗ₜ[K] T)) ((originalComparison B beta hbeta K).symm
        ((originalComparison B beta hbeta K) x))) =
    (originalComparison B beta hbeta K)
      ((T.toLinearMap.baseChange ℂ) ((originalComparison B beta hbeta K).symm
        ((originalComparison B beta hbeta K) x)))
  rw [Representation.Equiv.symm_apply_apply]
  apply congrArg (originalComparison B beta hbeta K)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    rw [RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv_tmul_apply,
      one_mul,LinearMap.baseChange_tmul]
    rfl

variable (words : Fin 6 × Bool → IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (bC : Module.Basis (Fin 6 × Bool) ℂ (IntertwiningMap (original B beta) (original B beta)))
  (hwords : ∀ i, comparison B beta hbeta K (1 ⊗ₜ[K] words i) = bC i)

include hwords in
/-- Independence is reflected from the established complex HL basis. -/
theorem whole_linearIndependent : LinearIndependent K words := by
  exact independent_of_baseChange_comparison
    (comparison B beta hbeta K).toLinearEquiv words bC hwords

include bC in
/-- Dimension is inherited from the actual full commutant scalar extension. -/
theorem whole_card_eq_finrank : Fintype.card (Fin 6 × Bool) = Module.finrank K EK := by
  calc
    Fintype.card (Fin 6 × Bool) = Module.finrank ℂ EC := (Module.finrank_eq_card_basis bC).symm
    _ = Module.finrank ℂ (ℂ ⊗[K] EK) := (comparison B beta hbeta K).toLinearEquiv.finrank_eq.symm
    _ = Module.finrank K EK := Module.finrank_baseChange

/-- The SAME twelve words are a basis of the entire coefficient commutant. -/
def wholeBasis : Module.Basis (Fin 6 × Bool) K EK :=
  basisOfLinearIndependentOfCardEqFinrank
    (whole_linearIndependent B beta hbeta K words bC hwords)
    (whole_card_eq_finrank B beta hbeta K bC)

@[simp] theorem wholeBasis_apply (i : Fin 6 × Bool) :
    wholeBasis B beta hbeta K words bC hwords i = words i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (whole_linearIndependent B beta hbeta K words bC hwords)
    (whole_card_eq_finrank B beta hbeta K bC)) i

include hwords in
/-- Rational/field spanning is a derived conclusion, not a source assumption. -/
theorem whole_span : Submodule.span K (Set.range words) = ⊤ := by
  have hb := (wholeBasis B beta hbeta K words bC hwords).span_eq
  have he : (⇑(wholeBasis B beta hbeta K words bC hwords) : (Fin 6 × Bool) → EK) = words :=
    funext (wholeBasis_apply B beta hbeta K words bC hwords)
  rw [he] at hb
  exact hb

set_option pp.maxSteps 20000 in
#check wholeBasis
set_option pp.maxSteps 20000 in
#check whole_span
end Feit.B3LinearOriginalHLBasisDescentR49
