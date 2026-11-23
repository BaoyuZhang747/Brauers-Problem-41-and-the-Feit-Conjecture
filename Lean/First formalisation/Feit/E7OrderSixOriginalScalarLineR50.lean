import Feit.E7OrderSixOriginalAllPairedR48
import Mathlib.Data.Nat.Factorization.Defs

/-! The SAME original signed Jordan source gives the scalar line of every
single-label parent. Its t^2 coordinate gives a 2^r period, hence the required
lower-field period and positive p-power fixation. The parent trace is the
native central-character trace formula on the literal scalar inclusion.
No scalar trace, line-period or field-fixation outcome is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalScalarLineR50
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7D4OriginalCentralCensusR45

variable {N C : Type} [Group N] [Fintype N] [CommGroup C]
  {zN : Subgroup.center N}
  (Z : SignedSource N zN FactorFixedLabel component) (eC : C ≃* Z.Fscalarˣ)

def lambda (_i : SingleIndex) : C →* ℂˣ :=
  (Z.duality Z.u).comp eC.toMonoidHom

private theorem source_period (r : ℕ) (ht : Z.family.jdT^(2^(r+1))=1) :
    Z.u^(2^r)=1 := by
  apply Z.hinc
  rw [map_pow,Z.hcoordinate,map_one]
  calc
    (Z.family.jdT^2)^(2^r)=Z.family.jdT^(2^(r+1)) := by
      rw [← pow_mul,Nat.pow_succ,Nat.mul_comm 2]
    _=1 := ht

private theorem lambda_small_period (r : ℕ) (ht : Z.family.jdT^(2^(r+1))=1)
    (i : SingleIndex) (c : C) : lambda Z eC i c ^ (2^r)=1 := by
  have hd : (Z.duality Z.u)^(2^r)=1 := by
    rw [← map_pow,source_period Z r ht,map_one]
  have hv := DFunLike.congr_fun hd (eC c)
  simpa only [lambda,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.pow_apply,MonoidHom.one_apply] using hv

theorem original_lambda_period (r : ℕ) (ht : Z.family.jdT^(2^(r+1))=1)
    (i : SingleIndex) (c : C) :
    (lambda Z eC i c : ℂ)^Nat.lcm 12 (2^(r+1))=1 := by
  have hd : 2^r ∣ Nat.lcm 12 (2^(r+1)) :=
    (show 2^r ∣ 2^(r+1) from ⟨2,Nat.pow_succ 2 r⟩).trans (Nat.dvd_lcm_right _ _)
  obtain ⟨k,hk⟩ := hd
  have h := lambda_small_period Z eC r ht i c
  have hp : lambda Z eC i c ^ Nat.lcm 12 (2^(r+1))=1 := by
    rw [hk,pow_mul,h,one_pow]
  simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
    congrArg (fun z : ℂˣ => (z : ℂ)) hp

theorem original_lambda_fixed (r : ℕ) (ht : Z.family.jdT^(2^(r+1))=1)
    (hr : r=(Z.family.p-1).factorization 2) (i : SingleIndex) (c : C) :
    lambda Z eC i (c^Z.family.p)=lambda Z eC i c := by
  have hd : 2^r ∣ Z.family.p-1 := by
    rw [hr]
    exact Nat.ordProj_dvd (Z.family.p-1) 2
  obtain ⟨k,hk⟩ := hd
  have hp : lambda Z eC i c ^ (Z.family.p-1)=1 := by
    rw [hk,pow_mul,lambda_small_period Z eC r ht i c,one_pow]
  rw [map_pow,← Nat.sub_add_cancel Z.family.hp.one_lt.le,pow_succ,hp,one_mul]

theorem original_parent_scalar {A : Type} [Group A]
    (scalar : A →* C) (centralRegular : A →* Z.family.jdH)
    (hcoordinate : ∀ z, centralRegular z=(Z.scalar (eC (scalar z)) : Z.family.jdH))
    (i : SingleIndex) (z : A) :
    (Z.family.jdJ.character (Z.family.jdIota Z.family.jdT * Z.family.jdY)
      (singleLabel i)).realization.character (centralRegular z)=
      ((Z.family.jdJ.character (Z.family.jdIota Z.family.jdT * Z.family.jdY)
        (singleLabel i)).realization.degree : ℂ) * (lambda Z eC i (scalar z) : ℂ) := by
  rw [hcoordinate]
  rw [OrdinaryIrreducibleCharacter.character_center]
  have hc := DFunLike.congr_fun (Z.signSource.central_formula (singleLabel i))
    (eC (scalar z))
  change (Z.family.jdJ.character (Z.family.jdIota Z.family.jdT * Z.family.jdY)
    (singleLabel i)).realization.centralCharacter (Z.scalar (eC (scalar z)))=
      Z.duality Z.u (eC (scalar z)) at hc
  rw [hc]
  rfl

set_option pp.maxSteps 20000 in
#check original_lambda_period
set_option pp.maxSteps 20000 in
#check original_lambda_fixed
set_option pp.maxSteps 20000 in
#check original_parent_scalar
end Feit.E7OrderSixOriginalScalarLineR50
