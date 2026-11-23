import Feit.CenteredStandardSpecialUnitaryR3
import Feit.LangFixedTransporterR3

/-! The literal standard inverse-q fixed matrices over the same algebraic
extension are the original identity-Gram GU over the embedded quadratic
finite field. Entry descent, determinant transport and the determinant-one
restriction are proved from the actual matrix equations. No Lang or form
classification input is used. Rank zero is included. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardUnitaryFixedPointsR6
open Matrix MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open FiniteUnitaryFixedMatricesR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] (n : ℕ)

def standardF : MulAut (GeneralLinearGroup (Fin n) L) :=
  twisted (qFrobeniusEquiv F L) 1

def fixedGU : Subgroup (GeneralLinearGroup (Fin n) L) :=
  LangFixedTransporterR3.fixedSubgroup (standardF F L n)

theorem standardF_apply (g : GeneralLinearGroup (Fin n) L) :
    standardF F L n g=inverseTranspose (coefficients (qFrobeniusEquiv F L) g) := by
  simp only [standardF,twisted_apply,inv_one,one_mul,mul_one]

theorem mem_fixedGU (g : GeneralLinearGroup (Fin n) L) :
    g∈fixedGU F L n ↔ (g.val.map (qFrobeniusEquiv F L)).transpose*g.val=1 := by
  change g∈unitaryGroup (qFrobeniusEquiv F L) 1 ↔ _
  rw [mem_unitaryGroup,Units.val_one,mul_one]

theorem coefficient_square (g : fixedGU F L n) :
    coefficients ((qFrobeniusEquiv F L).trans (qFrobeniusEquiv F L)) g.val=g.val :=
  coefficient_square_fixed (qFrobeniusEquiv F L) 1 g.val
    (by
      change ((qFrobeniusEquiv F L).toRingHom.mapMatrix 1).transpose=1
      rw [map_one,Matrix.transpose_one]) g.property

variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

include hquad in
theorem entries_pow_card (g : fixedGU F L n) (i j : Fin n) :
    g.val.val i j ^ Nat.card K=g.val.val i j := by
  have he := congrArg (fun u : GeneralLinearGroup (Fin n) L => u.val i j)
    (coefficient_square F L n g)
  change qFrobeniusEquiv F L (qFrobeniusEquiv F L (g.val.val i j))=_ at he
  rw [qFrobenius_square F K L hquad] at he
  exact he

include hquad in
theorem entries_range (g : fixedGU F L n) (i j : Fin n) :
    g.val.val i j∈Set.range e := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact (pow_card_eq_iff_range e.toRingHom _).mp (entries_pow_card F L n K hquad g i j)

def equiv : standardGU F K hquad n ≃* fixedGU F L n :=
  (quadraticUnitaryFixedEquiv F K L hquad e 1
    (by
      change ((QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingHom.mapMatrix 1).transpose=1
      rw [map_one,Matrix.transpose_one])).trans
    (MulEquiv.subgroupCongr (by
      rw [map_one]
      rfl))

@[simp] theorem equiv_toGL (g : standardGU F K hquad n) :
    (equiv F L n K hquad e g).val=unitEmbedding e.toRingHom g.val := rfl

@[simp] theorem equiv_val (g : standardGU F K hquad n) :
    (equiv F L n K hquad e g).val.val=g.val.val.map e := rfl

@[simp] theorem equiv_inv (g : standardGU F K hquad n) :
    (equiv F L n K hquad e g).val.inv=g.val.inv.map e := rfl

theorem equiv_det (g : standardGU F K hquad n) :
    (equiv F L n K hquad e g).val.val.det=e g.val.val.det := by
  rw [equiv_val]
  exact (e.toRingHom.map_det g.val.val).symm

theorem equiv_det_unit (g : standardGU F K hquad n) :
    GeneralLinearGroup.det (equiv F L n K hquad e g).val=
      Units.map e.toMonoidHom (GeneralLinearGroup.det g.val) :=
  Units.ext (equiv_det F L n K hquad e g)

theorem equiv_symm_embedding (g : fixedGU F L n) :
    unitEmbedding e.toRingHom ((equiv F L n K hquad e).symm g).val=g.val := by
  exact congrArg Subtype.val ((equiv F L n K hquad e).apply_symm_apply g)

theorem equiv_det_one_iff (g : standardGU F K hquad n) :
    (equiv F L n K hquad e g).val.val.det=1 ↔ g.val.val.det=1 := by
  rw [equiv_det,←map_one e]
  exact e.injective.eq_iff

def fixedSU : Subgroup (GeneralLinearGroup (Fin n) L) :=
  fixedGU F L n ⊓ (GeneralLinearGroup.det (n:=Fin n) (R:=L)).ker

theorem mem_fixedSU (g : GeneralLinearGroup (Fin n) L) :
    g∈fixedSU F L n ↔ g∈fixedGU F L n ∧ g.val.det=1 := by
  simp only [fixedSU,Subgroup.mem_inf,MonoidHom.mem_ker,Units.ext_iff]
  rfl

def toFixedGU : fixedSU F L n →* fixedGU F L n where
  toFun g := ⟨g.val,g.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def specialEquiv : standardSU F K hquad n ≃* fixedSU F L n where
  toFun g := ⟨(equiv F L n K hquad e (toGU F K hquad n g)).val,
    (mem_fixedSU F L n _).mpr ⟨(equiv F L n K hquad e (toGU F K hquad n g)).property,
      (equiv_det_one_iff F L n K hquad e _).mpr
        ((mem_standardSU F K hquad n g.val).mp g.property).2⟩⟩
  invFun g := ⟨((equiv F L n K hquad e).symm (toFixedGU F L n g)).val,
    (mem_standardSU F K hquad n _).mpr
      ⟨((equiv F L n K hquad e).symm (toFixedGU F L n g)).property,by
        apply (equiv_det_one_iff F L n K hquad e _).mp
        rw [MulEquiv.apply_symm_apply]
        exact ((mem_fixedSU F L n g.val).mp g.property).2⟩⟩
  left_inv g := by
    apply Subtype.ext
    exact congrArg (fun u : standardGU F K hquad n => u.val)
      ((equiv F L n K hquad e).symm_apply_apply
      (toGU F K hquad n g))
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun u : fixedGU F L n => u.val)
      ((equiv F L n K hquad e).apply_symm_apply
      (toFixedGU F L n g))
  map_mul' g h := by
    apply Subtype.ext
    exact congrArg (fun u : fixedGU F L n => u.val)
      ((equiv F L n K hquad e).map_mul
      (toGU F K hquad n g) (toGU F K hquad n h))

@[simp] theorem specialEquiv_toGU (g : standardSU F K hquad n) :
    toFixedGU F L n (specialEquiv F L n K hquad e g)=
      equiv F L n K hquad e (toGU F K hquad n g) := rfl

@[simp] theorem specialEquiv_toGL (g : standardSU F K hquad n) :
    (specialEquiv F L n K hquad e g).val=unitEmbedding e.toRingHom g.val := rfl

end Feit.StandardUnitaryFixedPointsR6
