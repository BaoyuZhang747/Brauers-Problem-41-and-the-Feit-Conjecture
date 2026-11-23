import Feit.B3LinearOriginalFieldModelComparisonR48
import Feit.CoefficientTransportPowerR14
import Feit.RadicalAverageTransportR14
import Feit.HeckeBlockRangeCorrectionR14

/-! The ordinary prime-field action on the SAME rational-line coinduction.
Borel/line stability constructs literal inverse pullback. Stable averaging
subgroups and fixed representatives derive commutation with the actual raw
operators. No field covariance, operator commutation or period is supplied.
This is ordinary group-field action, distinct from coefficient Galois action. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalFieldOperatorsR49
open Representation B3LinearOriginalInducedResponseR48
open B3LinearOriginalFieldModelComparisonR48
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalSemilinearReturnR13 (transport)
open RadicalAverageTranslationR14 (theta)

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ) (phi : MulAut G)
  (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b)=beta b)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))

include hline in
theorem field_line_fixed (b : B) :
    fieldLine B beta hbeta K (subgroupEquiv phi B B hB b)=fieldLine B beta hbeta K b := by
  have hv : RationalLineInductionR32.rationalValue beta hbeta
      (subgroupEquiv phi B B hB b)=RationalLineInductionR32.rationalValue beta hbeta b := by
    apply Rat.cast_injective (α := ℂ)
    rw [RationalLineInductionR32.rationalValue_cast,
      RationalLineInductionR32.rationalValue_cast,hline]
  have hr : RationalLineInductionR32.rationalLine beta hbeta
      (subgroupEquiv phi B B hB b)=RationalLineInductionR32.rationalLine beta hbeta b := by
    change Algebra.lsmul ℚ ℚ (Fin 1 → ℚ) _=Algebra.lsmul ℚ ℚ (Fin 1 → ℚ) _
    exact congrArg (Algebra.lsmul ℚ ℚ (Fin 1 → ℚ)) hv
  change Matrix.toLin' ((LinearMap.toMatrix' _).map (algebraMap ℚ K))=
    Matrix.toLin' ((LinearMap.toMatrix' _).map (algebraMap ℚ K))
  rw [hr]

def fieldEquiv : fieldSpace B beta hbeta K ≃ₗ[K] fieldSpace B beta hbeta K :=
  (CoinducedCoefficientTransportR13.equiv phi B B hB
    (fieldLine B beta hbeta K) (fieldLine B beta hbeta K) (LinearEquiv.refl K _)
    (fun b v => by simpa only [LinearEquiv.refl_apply,field_line_fixed B beta hbeta K phi hB hline]
      using (rfl : fieldLine B beta hbeta K b v=fieldLine B beta hbeta K b v))).toLinearEquiv

def fieldUnit : (Module.End K (fieldSpace B beta hbeta K))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (fieldEquiv B beta hbeta K phi hB hline)

theorem field_value (f : fieldSpace B beta hbeta K) (x : G) :
    ((fieldUnit B beta hbeta K phi hB hline).val f).val x=f.val (phi.symm x) := rfl

theorem field_raw_value (f : fieldSpace B beta hbeta K) :
    ((fieldUnit B beta hbeta K phi hB hline).val f).val=
      transport phi (1 : Module.End K (Fin 1 → K)) f.val := rfl

theorem field_right (g : G) (f : fieldSpace B beta hbeta K) :
    (fieldUnit B beta hbeta K phi hB hline).val (fieldInduction B beta hbeta K g f)=
      fieldInduction B beta hbeta K (phi g) ((fieldUnit B beta hbeta K phi hB hline).val f) := by
  apply Subtype.ext
  funext x
  change f.val (phi.symm x*g)=f.val (phi.symm (x*phi g))
  rw [map_mul,phi.symm_apply_apply]

theorem field_conjugation (g : G) :
    (fieldUnit B beta hbeta K phi hB hline).val * fieldInduction B beta hbeta K g *
      (fieldUnit B beta hbeta K phi hB hline).inv=fieldInduction B beta hbeta K (phi g) := by
  apply LinearMap.ext
  intro f
  change (fieldUnit B beta hbeta K phi hB hline).val
    (fieldInduction B beta hbeta K g ((fieldUnit B beta hbeta K phi hB hline).inv f))=_
  rw [field_right]
  have hi := congrArg (fun T : Module.End K (fieldSpace B beta hbeta K) => T f)
    (fieldUnit B beta hbeta K phi hB hline).val_inv
  exact congrArg (fieldInduction B beta hbeta K (phi g)) hi

theorem field_pow_value (m : ℕ) (f : fieldSpace B beta hbeta K) :
    (((fieldUnit B beta hbeta K phi hB hline).val ^ m) f).val=
      (transport phi (1 : Module.End K (Fin 1 → K)) ^ m) f.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,field_raw_value,ih]

theorem field_period : fieldUnit B beta hbeta K phi hB hline ^ orderOf phi=1 := by
  apply Units.ext
  change (fieldUnit B beta hbeta K phi hB hline).val ^ orderOf phi=1
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [field_pow_value,CoefficientTransportPowerR14.transport_pow,pow_orderOf_eq_one,one_pow,
    CoefficientTransportPowerR14.transport_one]
  rfl

include hline in
theorem original_average_commutes
    (T : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
    (U : Subgroup G) (n : G) (c : K)
    (hT : ∀ f, (T f).val=c • theta (K := K) U n f.val)
    (hU : U.map phi.toMonoidHom=U) (hn : phi n=n) :
    Commute (fieldUnit B beta hbeta K phi hB hline).val T.toLinearMap := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change ((fieldUnit B beta hbeta K phi hB hline).val (T f)).val=
    (T ((fieldUnit B beta hbeta K phi hB hline).val f)).val
  rw [field_raw_value,hT,hT,field_raw_value,map_smul]
  have hh := LinearMap.congr_fun
    (RadicalAverageTransportR14.transport_theta phi
      (1 : Module.End K (Fin 1 → K)) U n) f.val
  rw [hU,hn] at hh
  exact congrArg (fun v : G → Fin 1 → K => c • v) hh

set_option pp.maxSteps 20000 in
#check field_period
set_option pp.maxSteps 20000 in
#check original_average_commutes
end Feit.B3LinearOriginalFieldOperatorsR49
