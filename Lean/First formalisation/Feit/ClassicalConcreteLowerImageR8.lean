import Feit.ClassicalConcreteTorusPointsR8

/-! The chosen rational lower group is the literal Cp-image of the source
lower group inside the target ambient rational SL group. It is not identified
with the pre-existing target weight subgroup. All inclusions retain matrices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteLowerImageR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalConcreteTorusPointsR8 GeneralLinearWeightCentralizerR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
local notation "Ds" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw

def sourceInclusion : rationalGroup F L Ds true →* rationalGroup F L Ds false where
  toFun x := ⟨x.val,x.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def lowerHom : rationalGroup F L Ds true →* rationalGroup F L D false :=
  (primalMap F L D p w hw C hC).comp (sourceInclusion F L D p w hw)

theorem lowerHom_val (x : rationalGroup F L Ds true) :
    (lowerHom F L D p w hw C hC x).val=
      C*(show GeneralLinearGroup (Fin D.n) L from x.val)*C⁻¹ := rfl

theorem lowerHom_injective : Function.Injective (lowerHom F L D p w hw C hC) := by
  intro x y h
  apply Subtype.ext
  apply (MulAut.conj C).injective
  exact congrArg Subtype.val h

def image : Subgroup (rationalGroup F L D false) :=
  (lowerHom F L D p w hw C hC).range

def imageEquiv : rationalGroup F L Ds true ≃* image F L D p w hw C hC :=
  MulEquiv.ofBijective (lowerHom F L D p w hw C hC).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (lowerHom_injective F L D p w hw C hC),
      (lowerHom F L D p w hw C hC).rangeRestrict_surjective⟩

theorem inclusion_square (x : rationalGroup F L Ds true) :
    (imageEquiv F L D p w hw C hC x).val=
      primalMap F L D p w hw C hC (sourceInclusion F L D p w hw x) := rfl

theorem imageEquiv_val (x : rationalGroup F L Ds true) :
    (imageEquiv F L D p w hw C hC x).val.val=
      C*(show GeneralLinearGroup (Fin D.n) L from x.val)*C⁻¹ := rfl

theorem mem_image_iff (g : rationalGroup F L D false) :
    g∈image F L D p w hw C hC ↔ C⁻¹*g.val*C∈centralizer (Fin D.n) w L := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [lowerHom_val]
    have heq : C⁻¹*(C*(show GeneralLinearGroup (Fin D.n) L from x.val)*C⁻¹)*C=x.val := by group
    rw [heq]
    exact x.property.2
  · intro hg
    let E:=MatrixFrobeniusConjugacyR8.specialEquiv (Fin D.n) L D.permutation p D.graph
      (qFrobeniusEquiv F L) C hC
    let x : rationalGroup F L Ds true := ⟨(E.symm g).val,⟨(E.symm g).property,hg⟩⟩
    refine ⟨x,?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val (E.apply_symm_apply g)

end Feit.ClassicalConcreteLowerImageR8
