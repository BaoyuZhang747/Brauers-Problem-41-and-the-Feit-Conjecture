import Feit.B3LinearOriginalAverageWordsR49
import Feit.B3LinearOriginalSelectedBaseChangeR49

/-! Literal selected operator and signed-projector source comparison. The
same original three averaging formulas derive ambient conjugation; the
same central shape polynomial derives the selected range comparison. Local
restriction identities and the matrix-unit word formula then derive the
signed projector comparison, with no conjugation outcome input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct BigOperators
namespace Feit.B3LinearOriginalSelectedAverageSignR49
open Representation RadicalAverageTranslationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalAverageBaseChangeR49 B3LinearOriginalWordBaseChangeR49
open B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46 B3LinearSignProjectorsR46
open B3LinearOriginalAverageWordsR49 B3LinearOriginalSelectedBaseChangeR49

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

variable
  (pK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (pC : IntertwiningMap (original B beta) (original B beta))
  (hpK : IsIdempotentElem pK) (hpC : IsIdempotentElem pC)
  (coeff : Fin 6 → K)
  (hpolyK : pK.toLinearMap = ∑ k, @SMul.smul K (Module.End K (fieldSpace B beta hbeta K))
      (fieldEndModule B beta hbeta K).toSMul (coeff k)
      (word (TK 0).toLinearMap (TK 1).toLinearMap k))
  (hpolyC : pC.toLinearMap = ∑ k, algebraMap K ℂ (coeff k) •
    word (TC 0).toLinearMap (TC 1).toLinearMap k)

local instance selectedKAdd : AddCommGroup ↥pK.range.toSubmodule :=
  Submodule.addCommGroup pK.range.toSubmodule
local instance selectedKModule : Module K ↥pK.range.toSubmodule :=
  Submodule.module pK.range.toSubmodule
private def endModule {k V : Type*} [Field k] [AddCommGroup V] [Module k V] :
    Module k (Module.End k V) :=
  LinearMap.module (S := k) (R := k) (R₂ := k) (M := V) (M₂ := V) (σ₁₂ := RingHom.id k)

local instance selectedEndModule : Module K (Module.End K ↥pK.range.toSubmodule) :=
  @endModule K ↥pK.range.toSubmodule (inferInstance : Field K)
    (selectedKAdd B beta hbeta K pK) (selectedKModule B beta hbeta K pK)

local instance selectedCAdd : AddCommGroup ↥pC.range.toSubmodule :=
  Submodule.addCommGroup pC.range.toSubmodule
local instance selectedCModule : Module ℂ ↥pC.range.toSubmodule :=
  Submodule.module pC.range.toSubmodule

def selectedComparisonOfAverages : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) pK.range.toRepresentation)
    pC.range.toRepresentation :=
  selectedComparison B beta hbeta K pK pC hpK hpC
    (original_shape_conjugation B beta hbeta K TK TC U n c hTK hTC pK pC coeff hpolyK hpolyC)

local notation "E" => selectedComparisonOfAverages B beta hbeta K TK TC U n c hTK hTC
  pK pC hpK hpC coeff hpolyK hpolyC

variable
  (LK : Fin 3 → IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)
  (LC : Fin 3 → IntertwiningMap pC.range.toRepresentation pC.range.toRepresentation)
  (hLK : ∀ i (x : ↥pK.range.toSubmodule), (LK i x : fieldSpace B beta hbeta K) = TK i x)
  (hLC : ∀ i (x : ↥pC.range.toSubmodule), (LC i x : Space B beta) = TC i x)

include hLK hLC in
theorem original_selected_average_conjugation (i : Fin 3) :
    (E).toLinearEquiv.conj ((LK i).toLinearMap.baseChange ℂ) = (LC i).toLinearMap :=
  original_selected_operator_conjugation
    (fieldInduction B beta hbeta K) (original B beta) (originalComparison B beta hbeta K)
    pK hpK pC hpC
    (original_shape_conjugation B beta hbeta K TK TC U n c hTK hTC pK pC coeff hpolyK hpolyC)
    (LK i) (TK i) (LC i) (TC i) (hLK i) (hLC i)
    (original_average_conjugation B beta hbeta K (TK i) (TC i)
      (U i) (n i) (c i) (hTK i) (hTC i))

include hLK hLC in
theorem original_selected_signed_conjugation
    (aK : Fin 3 → (Module.End K ↥pK.range.toSubmodule)ˣ)
    (aC : Fin 3 → (Module.End ℂ ↥pC.range.toSubmodule)ˣ)
    (haK : ∀ i, (aK i).val = (LK i).toLinearMap)
    (haC : ∀ i, (aC i).val = (LC i).toLinearMap)
    (eK : Module.End K ↥pK.range.toSubmodule)
    (eC : Module.End ℂ ↥pC.range.toSubmodule)
    (matrixCoeff : Fin 6 → K)
    (heK : eK = ∑ k, @SMul.smul K (Module.End K ↥pK.range.toSubmodule)
      (selectedEndModule B beta hbeta K pK).toSMul (matrixCoeff k)
      (word (aK 0).val (aK 1).val k))
    (heC : eC = ∑ k, algebraMap K ℂ (matrixCoeff k) • word (aC 0).val (aC 1).val k)
    (t : K) (ht : t ≠ 0) (htC : algebraMap K ℂ t ≠ 0) :
    (E).toLinearEquiv.conj
      ((projector (K := K) eK (normalized (corrected (aK 0) (aK 1) (aK 2)) t ht)).baseChange ℂ) =
      projector (K := ℂ) eC
        (normalized (corrected (aC 0) (aC 1) (aC 2)) (algebraMap K ℂ t) htC) := by
  have ha (i : Fin 3) : operatorMap (E).toLinearEquiv (aK i).val = (aC i).val := by
    rw [haK i, haC i]
    exact original_selected_average_conjugation B beta hbeta K TK TC U n c hTK hTC
      pK pC hpK hpC coeff hpolyK hpolyC LK LC hLK hLC i
  have he : operatorMap (E).toLinearEquiv eK = eC :=
    original_polynomial_conjugation (E).toLinearEquiv
      (aK 0).val (aK 1).val eK (aC 0).val (aC 1).val eC matrixCoeff
      (ha 0) (ha 1) heK heC
  exact original_signed_projector_conjugation (E).toLinearEquiv
    (aK 0) (aK 1) (aK 2) (aC 0) (aC 1) (aC 2) eK eC
    (ha 0) (ha 1) (ha 2) he t ht htC

set_option pp.maxSteps 20000 in
#check selectedComparisonOfAverages
set_option pp.maxSteps 20000 in
#check original_selected_average_conjugation
set_option pp.maxSteps 20000 in
#check original_selected_signed_conjugation
end Feit.B3LinearOriginalSelectedAverageSignR49
