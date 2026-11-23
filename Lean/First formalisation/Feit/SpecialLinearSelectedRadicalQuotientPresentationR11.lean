import Feit.SpecialLinearSelectedRadicalProductPresentationR10
import Feit.HomogeneousQuotientSubgroupIsoR8

/-! The actual constant and varying quotient presentations induced by the
selected radical model isomorphisms. Each quotient comparison preserves its
original quotient map and the SAME selected frames C0*H_j. The two model
quotients are separate: this is not a constant-versus-varying Lang comparison,
a reducedness statement, or a BDR compact-support input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearSelectedRadicalQuotientPresentationR11
open AlgebraicHomogeneousQuotientStatementR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearSelectedRadicalProductPresentationR10

variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (v : Equiv.Perm I)
  (hv : ∀i j,w (v i)=w (v j) ↔ w i=w j)
  (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer I w L)
  (Y C0 : GeneralLinearGroup I L) (hH0 : H 0=1)
  (hstep : ∀j,Y*StandardUnitaryMatrixActionsR7.matrixAction L
    (iterateFrobeniusEquiv L p k) b (C0*(H j).val)=
    C0*(H (j+1)).val*MatrixPermutationConjugationR3.permutationUnit L v)
  (r : ℕ)

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

variable (Qc : QuotientData L
  (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
  (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L I w b 1 r)
  (ConstantSkewSpecialLinearLangR8.constantInclusion L I p w k b 1 Y C0 r))
  (Mc : QuotientData L
    (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
    (∏ᶜ fun _ : Fin (r+1)=>strictGroup L I w)
    (constantModelInclusion L I w H C0 r))

def constantQuotientIso : Qc.quotient ≅ Mc.quotient :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso L Qc Mc
    (constantIso L I w b H C0 r)
    (constant_square L I p w k b H Y C0 r)

theorem constant_quotient_square :
    Qc.quotientMap ≫ (constantQuotientIso L I p w k b H Y C0 r Qc Mc).hom=
      Mc.quotientMap :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso_square L Qc Mc
    (constantIso L I w b H C0 r)
    (constant_square L I p w k b H Y C0 r)

variable (Qv : QuotientData L
  (∏ᶜ VaryingSkewSpecialLinearLangR8.ambientFactors L I r)
  (∏ᶜ VaryingSkewSpecialLinearLangR8.radicals L I w b 1 r)
  (VaryingSkewSpecialLinearLangR8.radicalInclusion L I p w k b 1 Y C0 r))
  (Mv : QuotientData L
    (∏ᶜ VaryingSkewSpecialLinearLangR8.ambientFactors L I r)
    (∏ᶜ fun j : Fin (r+1)=>strictGroup L I
      (SpecialLinearSkewStrictFamilyR8.weight I w b v j.val))
    (varyingModelInclusion L I w b v H C0 r))

include hv hH0 hstep in
def varyingQuotientIso : Qv.quotient ≅ Mv.quotient :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso L Qv Mv
    (varyingIso L I p w k b v hv H Y C0 hH0 hstep r)
    (varying_square L I p w k b v hv H Y C0 hH0 hstep r)

theorem varying_quotient_square :
    Qv.quotientMap ≫
      (varyingQuotientIso L I p w k b v hv H Y C0 hH0 hstep r Qv Mv).hom=
      Mv.quotientMap :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso_square L Qv Mv
    (varyingIso L I p w k b v hv H Y C0 hH0 hstep r)
    (varying_square L I p w k b v hv H Y C0 hH0 hstep r)

end Feit.SpecialLinearSelectedRadicalQuotientPresentationR11
