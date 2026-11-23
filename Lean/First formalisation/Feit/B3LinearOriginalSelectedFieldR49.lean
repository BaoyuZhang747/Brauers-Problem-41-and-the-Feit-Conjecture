import Feit.B3LinearOriginalFieldOperatorsR49
import Feit.B3LinearOriginalProjectorR46

/-! Restrict the literal prime-field pullback to the original selected
A2 block. Its central shape is a six-word polynomial in the actual two
averages; the preceding source calculation therefore proves its stability.
The same range unit has the original period and group covariance. Literal
operator restrictions then yield the three commuting units required by the
upper source, without assuming their field invariance. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalSelectedFieldR49
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 B3LinearOriginalProjectorR46
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)
open HeckeBlockRangeCorrectionR14

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ) (phi : MulAut G)
  (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b)=beta b)

local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))

local instance fieldEndModule : Module K (Module.End K (fieldSpace B beta hbeta K)) :=
  LinearMap.module (S := K) (R := K) (R₂ := K)
    (M := fieldSpace B beta hbeta K) (M₂ := fieldSpace B beta hbeta K)
    (σ₁₂ := RingHom.id K)

local instance fieldEndSMul : SMul K (Module.End K (fieldSpace B beta hbeta K)) :=
  (fieldEndModule B beta hbeta K).toSMul

local notation "R" => fieldInduction B beta hbeta K
local notation "Q" => fieldUnit B beta hbeta K phi hB hline

variable (T : Fin 2 → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) (U : Fin 2 → Subgroup G)
  (n : Fin 2 → G) (c : Fin 2 → K)
  (hT : ∀ k f, (T k f).val=c k • theta (K := K) (U k) (n k) f.val)
  (hU : ∀ k, (U k).map phi.toMonoidHom=U k) (hn : ∀ k, phi (n k)=n k)

variable (p : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))

local instance selectedAdd : AddCommGroup ↥p.range.toSubmodule := Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module K ↥p.range.toSubmodule := Submodule.module p.range.toSubmodule

variable (coeff : Fin 6 → K)
  (hpexpr : p.toLinearMap=∑ k, @SMul.smul K (Module.End K (fieldSpace B beta hbeta K))
      (fieldEndModule B beta hbeta K).toSMul
      (coeff k) (word (T 0).toLinearMap (T 1).toLinearMap k))

include hT hU hn hpexpr in
theorem original_shape_commutes : Commute (Q).val p.toLinearMap := by
  have ha := original_average_commutes B beta hbeta K phi hB hline
    (T 0) (U 0) (n 0) (c 0) (hT 0) (hU 0) (hn 0)
  have hb := original_average_commutes B beta hbeta K phi hB hline
    (T 1) (U 1) (n 1) (c 1) (hT 1) (hU 1) (hn 1)
  have hw (k : Fin 6) : Commute (Q).val (word (T 0).toLinearMap (T 1).toLinearMap k) := by
    fin_cases k
    · exact Commute.one_right _
    · exact ha
    · exact hb
    · exact ha.mul_right hb
    · exact hb.mul_right ha
    · exact (ha.mul_right hb).mul_right ha
  rw [hpexpr]
  exact Commute.sum_right Finset.univ _ _ (fun k _ => (hw k).smul_right (coeff k))

def selectedField : (Module.End K ↥p.range.toSubmodule)ˣ :=
  rangeUnit p.toLinearMap Q
    (original_shape_commutes B beta hbeta K phi hB hline T U n c hT hU hn p coeff hpexpr)

local notation "QP" => selectedField B beta hbeta K phi hB hline T U n c hT hU hn p coeff hpexpr

theorem selected_value (x : ↥p.range.toSubmodule) : ((QP).val x : fieldSpace B beta hbeta K)=(Q).val x := rfl

theorem selected_period : QP ^ orderOf phi=1 :=
  rangeUnit_pow p.toLinearMap Q
    (original_shape_commutes B beta hbeta K phi hB hline T U n c hT hU hn p coeff hpexpr)
    (orderOf phi) (field_period B beta hbeta K phi hB hline)

theorem selected_covariance (g : G) :
    (QP).val * p.range.toRepresentation g * (QP).inv=p.range.toRepresentation (phi g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (Q).val (R g ((Q).inv (x : fieldSpace B beta hbeta K)))=R (phi g) (x : fieldSpace B beta hbeta K)
  exact LinearMap.congr_fun (field_conjugation B beta hbeta K phi hB hline g) x

/-- Specialize to each actual local T1, T2 and J unit. -/
theorem selected_operator_commutes
    (A : (Module.End K ↥p.range.toSubmodule)ˣ)
    (A0 : IntertwiningMap R R) (UA : Subgroup G) (nA : G) (cA : K)
    (hA0 : ∀ f, (A0 f).val=cA • theta (K := K) UA nA f.val)
    (hUA : UA.map phi.toMonoidHom=UA) (hnA : phi nA=nA)
    (hA : ∀ x : ↥p.range.toSubmodule, (A.val x : fieldSpace B beta hbeta K)=A0 x) :
    Commute QP A := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (Q).val (A.val x : fieldSpace B beta hbeta K)=
    (A.val ((QP).val x) : fieldSpace B beta hbeta K)
  rw [hA,hA]
  exact LinearMap.congr_fun
    (original_average_commutes B beta hbeta K phi hB hline A0 UA nA cA hA0 hUA hnA).eq x

set_option pp.maxSteps 20000 in
#check selectedField
set_option pp.maxSteps 20000 in
#check selected_operator_commutes
end Feit.B3LinearOriginalSelectedFieldR49
