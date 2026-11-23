import Feit.B3LinearOriginalSelectedShapeR49

/-! The two literal original connections needed by the six-character census.
The three central shape projectors sum to the original identity. Restricting
the inverse in C=(aba)^(-1)j is proved on the same selected range, so C^2
has exactly the selected RawShape action. No restriction outcome is assumed. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalCensusRestrictionsR49
open Representation StandardMatrixProductCornerR2 B3LinearOriginalBlockSelectionR49
open B3LinearCrossedOperatorsR46

variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (eta : MatrixProduct (K:=K) n →ₐ[K] IntertwiningMap rho rho)

theorem original_shape_sum : (∑ i : I, shapeProjector n rho eta i)=1 := by
  change (∑ i : I, eta (Pi.single i (1 : Matrix (n i) (n i) K)))=1
  rw [←map_sum,Finset.univ_sum_single]
  change eta (1 : MatrixProduct (K:=K) n)=1
  exact map_one eta

variable (i : I)
local notation "p" => shapeProjector n rho eta i
local notation "Rp" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (shapeProjector n rho eta i))
local instance selectedAdd : AddCommGroup ↥(p).range.toSubmodule :=
  Submodule.addCommGroup (p).range.toSubmodule
local instance selectedModule : Module K ↥(p).range.toSubmodule :=
  Submodule.module (p).range.toSubmodule

theorem selectedJ_inverse_apply
    (u : (IntertwiningMap rho rho)ˣ)
    (hu : Commute (shapeProjector n rho eta i) (u : IntertwiningMap rho rho))
    (x : ↥(p).range.toSubmodule) :
    (((selectedJ n rho eta i u hu).inv x) : V)=u.inv (x : V) := by
  let su := selectedJ n rho eta i u hu
  have hs : su.val (su.inv x)=x := by
    have hv := congrArg (fun T : IntertwiningMap Rp Rp => T x) su.val_inv
    simpa only [IntertwiningMap.mul_apply,IntertwiningMap.coe_one,id_eq] using hv
  have hv := selectedJ_apply n rho eta i u hu (su.inv x)
  have hi (v : V) : u.inv (u.val v)=v := by
    have he := congrArg (fun T : IntertwiningMap rho rho => T v) u.inv_val
    simpa only [IntertwiningMap.mul_apply,IntertwiningMap.coe_one,id_eq] using he
  calc
    (su.inv x : V)=u.inv (u.val (su.inv x : V)) := (hi _).symm
    _=u.inv (su.val (su.inv x) : V) := congrArg u.inv hv.symm
    _=u.inv (x : V) := congrArg (fun y : ↥(p).range.toSubmodule => u.inv (y : V)) hs

variable (a b j : (IntertwiningMap rho rho)ˣ)
  (ha : Commute (shapeProjector n rho eta i) (a : IntertwiningMap rho rho))
  (hb : Commute (shapeProjector n rho eta i) (b : IntertwiningMap rho rho))
  (hj : Commute (shapeProjector n rho eta i) (j : IntertwiningMap rho rho))
local notation "sa" => selectedJ n rho eta i a ha
local notation "sb" => selectedJ n rho eta i b hb
local notation "sj" => selectedJ n rho eta i j hj

theorem original_corrected_restriction (x : ↥(p).range.toSubmodule) :
    ((corrected sa sb sj).val x : V)=(corrected a b j).val (x : V) := by
  simp only [corrected,longest,mul_inv_rev,Units.val_mul,IntertwiningMap.mul_apply]
  change ((sa).inv ((sb).inv ((sa).inv ((sj).val x))) : V)=
    a.inv (b.inv (a.inv (j.val (x : V))))
  simp only [selectedJ_inverse_apply,selectedJ_apply]

theorem original_corrected_square_restriction (x : ↥(p).range.toSubmodule) :
    ((corrected a b j).val^2) (x : V)=
      (((corrected sa sb sj).val^2) x : V) := by
  simp only [pow_two,IntertwiningMap.mul_apply,original_corrected_restriction]

set_option pp.maxSteps 20000 in
#check original_shape_sum
set_option pp.maxSteps 20000 in
#check selectedJ_inverse_apply
set_option pp.maxSteps 20000 in
#check original_corrected_restriction
set_option pp.maxSteps 20000 in
#check original_corrected_square_restriction
end Feit.B3LinearOriginalCensusRestrictionsR49
