import Feit.B3ConnectedOriginalHLBasisDescentR50
import Feit.B3LinearOriginalAverageBaseChangeR49

/-! Literal original averages produce their own coefficient comparison and
the whole coefficient-field basis. The same subgroups, representatives and
normalizing scalars are used on both sides. Only the published full complex
HL basis and pointwise operator formulas are supplied. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalAverageBasisR50
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalInducedResponseR48 B3LinearOriginalHLBasisDescentR49
open B3ConnectedOriginalHLBasisDescentR50 B3LinearOriginalAverageBaseChangeR49
open RadicalAverageTranslationR14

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
  (U : W → Subgroup G) (representative : W → G) (scale : W → K)
  (hK : ∀ w (f : fieldSpace B beta hbeta K),
    (words w f).val=scale w • theta (K := K) (U w) (representative w) f.val)
  (hC : ∀ w (f : Space B beta),
    (bC w f).val=algebraMap K ℂ (scale w) • theta (K := ℂ) (U w) (representative w) f.val)

include hK hC in
theorem original_average_comparison (w : W) :
    comparison B beta hbeta K (1 ⊗ₜ[K] words w)=bC w := by
  apply IntertwiningMap.toLinearMap_injective (original B beta) (original B beta)
  change (comparison B beta hbeta K (1 ⊗ₜ[K] words w)).toLinearMap=(bC w).toLinearMap
  rw [comparison_one_tmul_toLinearMap]
  exact original_average_conjugation B beta hbeta K (words w) (bC w)
    (U w) (representative w) (scale w) (hK w) (hC w)

def originalAverageBasis : Module.Basis W K (IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :=
  B3ConnectedOriginalHLBasisDescentR50.originalBasis B beta hbeta K words bC
    (original_average_comparison B beta hbeta K words bC U representative scale hK hC)

@[simp] theorem originalAverageBasis_apply (w : W) :
    originalAverageBasis B beta hbeta K words bC U representative scale hK hC w=words w :=
  B3ConnectedOriginalHLBasisDescentR50.originalBasis_apply B beta hbeta K words bC
    (original_average_comparison B beta hbeta K words bC U representative scale hK hC) w

include hK hC in
theorem original_average_span : Submodule.span K (Set.range words)=⊤ :=
  B3ConnectedOriginalHLBasisDescentR50.original_span B beta hbeta K words bC
    (original_average_comparison B beta hbeta K words bC U representative scale hK hC)

set_option pp.maxSteps 20000 in
#check originalAverageBasis
set_option pp.maxSteps 20000 in
#check original_average_span
end Feit.B3ConnectedOriginalAverageBasisR50
