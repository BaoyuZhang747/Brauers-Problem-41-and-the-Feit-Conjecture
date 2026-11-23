import Feit.B3LinearOriginalWordBaseChangeR49

/-! Source composition on the original induced space. Three literal averages
produce all generator comparison equations. The same six-word shape formula
and the twelve original HL words then inherit base change. No generator
conjugation, commutant basis, model or character outcome is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct BigOperators
namespace Feit.B3LinearOriginalAverageWordsR49
open Representation RadicalAverageTranslationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalAverageBaseChangeR49 B3LinearOriginalWordBaseChangeR49
open B3LinearOriginalProjectorR46

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance originalAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance fieldAddCommGroup : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))

local instance fieldEndModule : Module K (Module.End K (fieldSpace B beta hbeta K)) :=
  LinearMap.module (S := K) (R := K) (R₂ := K)
    (M := fieldSpace B beta hbeta K) (M₂ := fieldSpace B beta hbeta K)
    (σ₁₂ := RingHom.id K)
local instance fieldEndSMul : SMul K (Module.End K (fieldSpace B beta hbeta K)) :=
  (fieldEndModule B beta hbeta K).toSMul

variable
  (TK : Fin 3 → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (TC : Fin 3 → IntertwiningMap (original B beta) (original B beta))
  (U : Fin 3 → Subgroup G) (n : Fin 3 → G) (c : Fin 3 → K)
  (hTK : ∀ i (f : fieldSpace B beta hbeta K),
    (TK i f).val = c i • theta (K := K) (U i) (n i) f.val)
  (hTC : ∀ i (f : Space B beta),
    (TC i f).val = algebraMap K ℂ (c i) • theta (K := ℂ) (U i) (n i) f.val)

include hTK hTC in
theorem original_average_generators (i : Fin 3) :
    operatorMap (originalComparison B beta hbeta K).toLinearEquiv (TK i).toLinearMap =
      (TC i).toLinearMap :=
  original_average_conjugation B beta hbeta K (TK i) (TC i)
    (U i) (n i) (c i) (hTK i) (hTC i)

include hTK hTC in
theorem original_shape_conjugation
    (pK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
    (pC : IntertwiningMap (original B beta) (original B beta))
    (coeff : Fin 6 → K)
    (hpK : pK.toLinearMap = ∑ k, @SMul.smul K (Module.End K (fieldSpace B beta hbeta K))
      (fieldEndModule B beta hbeta K).toSMul (coeff k)
      (word (TK 0).toLinearMap (TK 1).toLinearMap k))
    (hpC : pC.toLinearMap = ∑ k, algebraMap K ℂ (coeff k) •
      word (TC 0).toLinearMap (TC 1).toLinearMap k) :
    (originalComparison B beta hbeta K).toLinearEquiv.conj
      (pK.toLinearMap.baseChange ℂ) = pC.toLinearMap :=
  original_polynomial_conjugation (originalComparison B beta hbeta K).toLinearEquiv
    (TK 0).toLinearMap (TK 1).toLinearMap pK.toLinearMap
    (TC 0).toLinearMap (TC 1).toLinearMap pC.toLinearMap coeff
    (original_average_generators B beta hbeta K TK TC U n c hTK hTC 0)
    (original_average_generators B beta hbeta K TK TC U n c hTK hTC 1) hpK hpC

include hTK hTC in
theorem original_twelve_word_conjugation (l : Fin 6 × Bool) :
    operatorMap (originalComparison B beta hbeta K).toLinearEquiv
      (word (TK 0).toLinearMap (TK 1).toLinearMap l.1 *
        (if l.2 then (TK 2).toLinearMap else 1)) =
      word (TC 0).toLinearMap (TC 1).toLinearMap l.1 *
        (if l.2 then (TC 2).toLinearMap else 1) := by
  have h0 := original_average_generators B beta hbeta K TK TC U n c hTK hTC 0
  have h1 := original_average_generators B beta hbeta K TK TC U n c hTK hTC 1
  have h2 := original_average_generators B beta hbeta K TK TC U n c hTK hTC 2
  rcases l with ⟨k, b⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_one,
    original_word_map, h0, h1, h2]

set_option pp.maxSteps 20000 in
#check original_average_generators
set_option pp.maxSteps 20000 in
#check original_shape_conjugation
set_option pp.maxSteps 20000 in
#check original_twelve_word_conjugation
end Feit.B3LinearOriginalAverageWordsR49
