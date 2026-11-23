import Feit.B3LinearOriginalFieldModelComparisonR48

/-! Exact base change of the original induced averaging operators. The
existing coinduced scalar-extension equivalence is reused, with its pure
tensor formula exposed after the original rational-line identification.
Identical subgroup averages, representatives and coefficient scalars then
derive operator conjugation. No conjugation/trace/model outcome is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct BigOperators
namespace Feit.B3LinearOriginalAverageBaseChangeR49
open Representation RadicalAverageTranslationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48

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

private def comparisonOfLineEq
    (r : Representation K B (Fin 1 → K)) (s : Representation ℂ B (Fin 1 → ℂ))
    (h : coordinateScalarExtension (algebraMap K ℂ) r = s) : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) (Representation.coind B.subtype r))
    (Representation.coind B.subtype s) := by
  have E := CoinducedRadicalBaseChangeR13.representationEquiv (F := ℂ) B.subtype r
  rw [h] at E
  exact E

private theorem comparisonOfLineEq_tmul
    (r : Representation K B (Fin 1 → K)) (s : Representation ℂ B (Fin 1 → ℂ))
    (h : coordinateScalarExtension (algebraMap K ℂ) r = s)
    (a : ℂ) (f : Representation.coindV B.subtype r) (x : G) (i : Fin 1) :
    (comparisonOfLineEq B K r s h (a ⊗ₜ[K] f)).val x i =
      a * algebraMap K ℂ (f.val x i) := by
  subst s
  exact CoinducedRadicalBaseChangeR13.representationEquiv_tmul B.subtype r a f x i

theorem originalComparison_tmul (a : ℂ) (f : fieldSpace B beta hbeta K)
    (x : G) (i : Fin 1) :
    (originalComparison B beta hbeta K (a ⊗ₜ[K] f)).val x i =
      a * algebraMap K ℂ (f.val x i) :=
  comparisonOfLineEq_tmul B K (fieldLine B beta hbeta K)
    (linearCharacterRepresentation beta) (fieldLine_complexification B beta hbeta K) a f x i

variable
  (TK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (TC : IntertwiningMap (original B beta) (original B beta))
  (U : Subgroup G) (n : G) (c : K)
  (hTK : ∀ f : fieldSpace B beta hbeta K,
    (TK f).val = c • theta (K := K) U n f.val)
  (hTC : ∀ f : Space B beta,
    (TC f).val = algebraMap K ℂ c • theta (K := ℂ) U n f.val)

include hTK hTC in
theorem original_average_natural (z : ℂ ⊗[K] fieldSpace B beta hbeta K) :
    (originalComparison B beta hbeta K).toLinearEquiv (TK.toLinearMap.baseChange ℂ z) =
      TC.toLinearMap ((originalComparison B beta hbeta K).toLinearEquiv z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      have hK0 : TK.toLinearMap.baseChange ℂ
          (0 : ℂ ⊗[K] fieldSpace B beta hbeta K) = 0 :=
        (TK.toLinearMap.baseChange ℂ).map_zero
      have hE0 : (originalComparison B beta hbeta K).toLinearEquiv
          (0 : ℂ ⊗[K] fieldSpace B beta hbeta K) = (0 : Space B beta) :=
        (originalComparison B beta hbeta K).toLinearEquiv.toLinearMap.map_zero
      have hC0 : TC.toLinearMap (0 : Space B beta) = 0 := TC.toLinearMap.map_zero
      rw [hK0, hE0, hC0]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
      apply Subtype.ext
      funext x i
      change (originalComparison B beta hbeta K
        (TK.toLinearMap.baseChange ℂ (a ⊗ₜ[K] f))).val x i =
          (TC (originalComparison B beta hbeta K (a ⊗ₜ[K] f))).val x i
      rw [LinearMap.baseChange_tmul, originalComparison_tmul]
      change a * algebraMap K ℂ ((TK f).val x i) =
        (TC (originalComparison B beta hbeta K (a ⊗ₜ[K] f))).val x i
      rw [hTK, hTC]
      simp only [theta_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        map_mul, map_inv₀, map_natCast, map_sum, originalComparison_tmul]
      rw [← Finset.mul_sum]
      ring

include hTK hTC in
theorem original_average_conjugation :
    (originalComparison B beta hbeta K).toLinearEquiv.conj
      (TK.toLinearMap.baseChange ℂ) = TC.toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (originalComparison B beta hbeta K).surjective x
  simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] using
    original_average_natural B beta hbeta K TK TC U n c hTK hTC z

set_option pp.maxSteps 20000 in
#check originalComparison_tmul
set_option pp.maxSteps 20000 in
#check original_average_conjugation
end Feit.B3LinearOriginalAverageBaseChangeR49
