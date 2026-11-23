import Feit.RegularScalarKernelR8
import Feit.FiniteCyclicPowerKernelR6
import Feit.GeneralLinearDeterminantQuotientR3
import Feit.StandardUnitaryDeterminantQuotientR3
import Mathlib.GroupTheory.Index

/-! The actual scalar subgroup maps to the actual determinant quotient.
Under proved scalar/determinant coordinates this map is the nth-power map.
Its kernel and actual quotient by its image both have the stated gcd order;
no surjectivity of scalars onto the determinant quotient is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RegularScalarQuotientR8
open Matrix

section Transport
variable {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]
  (a : A ≃* C) (b : B ≃* D) (f : C→*B) (p : A→*D)
  (h : ∀x,b (f (a x))=p x)

def kernelEquiv : f.ker ≃* p.ker where
  toFun x := ⟨a.symm x.val,by
    change p (a.symm x.val)=1
    rw [←h,a.apply_symm_apply,x.property,map_one]⟩
  invFun x := ⟨a x.val,by
    apply b.injective
    rw [h,map_one]
    exact x.property⟩
  left_inv x := Subtype.ext (a.apply_symm_apply x.val)
  right_inv x := Subtype.ext (a.symm_apply_apply x.val)
  map_mul' x y := Subtype.ext (a.symm.map_mul x.val y.val)

include a h in
theorem range_map : f.range.map b.toMonoidHom=p.range := by
  ext y
  constructor
  · rintro ⟨z,⟨c,rfl⟩,rfl⟩
    refine ⟨a.symm c,?_⟩
    change p (a.symm c)=b (f c)
    rw [←h,a.apply_symm_apply]
  · rintro ⟨x,rfl⟩
    exact ⟨f (a x),⟨a x,rfl⟩,h x⟩

include a b h in
theorem range_index : f.range.index=p.range.index := by
  rw [←range_map a b f p h]
  exact (Subgroup.index_map_of_bijective (f:=b.toMonoidHom) b.bijective f.range).symm
end Transport

namespace Linear
variable (F : Type) [Field F] [Finite F] (n : ℕ) (hn : 0<n)
local notation "C" => MonoidHom.range (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F)
local notation "N" => GeneralLinearDeterminantQuotientR3.specialImage F (Fin n)

def scalarEquiv : Fˣ ≃* C := MonoidHom.ofInjective (RegularScalarKernelR8.Linear.scalar_injective F n hn)

def projection : C→* (GeneralLinearGroup (Fin n) F ⧸ N) := (QuotientGroup.mk' N).comp (C).subtype

theorem projection_ker : (projection F n).ker= (N).subgroupOf C := by
  ext x
  exact QuotientGroup.eq_one_iff x.val

theorem projection_coordinates [Nonempty (Fin n)] (x : Fˣ) :
    (GeneralLinearDeterminantQuotientR3.quotientEquiv F (Fin n))
      (projection F n (scalarEquiv F n hn x))=x^n := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) x)=x^n
  simp

theorem kernel_card (hn : 0<n) : Nat.card (projection F n).ker=Nat.gcd n (Nat.card F-1) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [Nat.card_congr (kernelEquiv (scalarEquiv F n hn)
    (GeneralLinearDeterminantQuotientR3.quotientEquiv F (Fin n))
    (projection F n) (powMonoidHom n) (projection_coordinates F n hn)).toEquiv,
    IsCyclic.card_powMonoidHom_ker,Nat.card_units,Nat.gcd_comm]

theorem cokernel_card (hn : 0<n) : Nat.card ((GeneralLinearGroup (Fin n) F ⧸ N) ⧸ (projection F n).range)=
    Nat.gcd n (Nat.card F-1) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  change (projection F n).range.index=_
  rw [range_index (scalarEquiv F n hn)
    (GeneralLinearDeterminantQuotientR3.quotientEquiv F (Fin n))
    (projection F n) (powMonoidHom n) (projection_coordinates F n hn)]
  exact FiniteFieldPowerIndexR3.units_power_index F n
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 QuadraticFiniteFieldTraceOneR2
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ) (hn : 0<n)
local notation "C" => MonoidHom.range (RegularScalarKernelR8.Unitary.scalar F K hquad n)
local notation "N" => StandardUnitaryDeterminantQuotientR3.specialImage F K hquad n

def scalarEquiv : normOneUnits F K hquad ≃* C :=
  MonoidHom.ofInjective (RegularScalarKernelR8.Unitary.scalar_injective F K hquad n hn)

def projection : C→* (standardGU F K hquad n ⧸ N) := (QuotientGroup.mk' N).comp (C).subtype

theorem projection_ker : (projection F K hquad n).ker= (N).subgroupOf C := by
  ext x
  exact QuotientGroup.eq_one_iff x.val

theorem projection_coordinates (x : normOneUnits F K hquad) :
    StandardUnitaryDeterminantQuotientR3.quotientEquiv F K hquad n hn
      (projection F K hquad n (scalarEquiv F K hquad n hn x))=x^n := by
  apply Subtype.ext
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) x.val)=x.val^n
  simp

theorem kernel_card (hn : 0<n) : Nat.card (projection F K hquad n).ker=Nat.gcd n (Nat.card F+1) := by
  letI : Finite K := finite_extension F K hquad
  rw [Nat.card_congr (kernelEquiv (scalarEquiv F K hquad n hn)
    (StandardUnitaryDeterminantQuotientR3.quotientEquiv F K hquad n hn)
    (projection F K hquad n) (powMonoidHom n) (projection_coordinates F K hquad n hn)).toEquiv,
    IsCyclic.card_powMonoidHom_ker,FiniteFieldPowerIndexR3.normOneUnits_card,Nat.gcd_comm]

theorem cokernel_card (hn : 0<n) : Nat.card ((standardGU F K hquad n ⧸ N) ⧸ (projection F K hquad n).range)=
    Nat.gcd n (Nat.card F+1) := by
  change (projection F K hquad n).range.index=_
  rw [range_index (scalarEquiv F K hquad n hn)
    (StandardUnitaryDeterminantQuotientR3.quotientEquiv F K hquad n hn)
    (projection F K hquad n) (powMonoidHom n) (projection_coordinates F K hquad n hn)]
  exact FiniteFieldPowerIndexR3.normOneUnits_power_index F K hquad n
end Unitary
end Feit.RegularScalarQuotientR8
