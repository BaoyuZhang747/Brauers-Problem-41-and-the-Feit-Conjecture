import Feit.SpecialLinearSelectedRadicalPresentationR10
import Feit.VaryingSkewSpecialLinearLangR8

/-! WORK ONLY. The categorical products of the selected radical model isos
preserve the literal original constant and varying product inclusions.
The target frames are the SAME C0*H_j. This is a concrete inclusion diagram,
not a comparison of the two Lang loci or a classical BDR recognition law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSelectedRadicalProductPresentationR10
open SpecialLinearStrictAlgebraicR8 SpecialLinearInnerGraphSchemeR8
open StandardUnitaryMatrixActionsR7
open HomogeneousQuotientFiniteProductR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (v : Equiv.Perm I)
  (hv : ∀i j,w (v i)=w (v j) ↔ w i=w j)
  (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer I w L)
  (Y C0 : GeneralLinearGroup I L) (hH0 : H 0=1)
  (hstep : ∀j,Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*(H j).val)=
    C0*(H (j+1)).val*MatrixPermutationConjugationR3.permutationUnit L v)
  (r : ℕ)

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

def constantModelInclusion : (∏ᶜ fun _ : Fin (r+1)=>strictGroup L I w) ⟶
    ∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r :=
  inclusion L (Fin (r+1)) (ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
    (fun _=>strictGroup L I w) (fun j=>SpecialLinearStrictAlgebraicR8.inclusion L I w ≫
      (innerHom L I (C0*(H j.val).val)).hom)

def constantIso : (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L I w b 1 r) ≅
    ∏ᶜ (fun _ : Fin (r+1)=>strictGroup L I w) :=
  Pi.mapIso (fun j=>SpecialLinearSelectedRadicalPresentationR10.constantIso
    L I w H C0 j.val)

theorem constant_square :
    (constantIso L I w b H C0 r).hom ≫ constantModelInclusion L I w H C0 r=
      ConstantSkewSpecialLinearLangR8.constantInclusion L I p w k b 1 Y C0 r := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,constantModelInclusion,inclusion_projection,
    ←Category.assoc,constantIso,Pi.mapIso_hom_π,Category.assoc,
    SpecialLinearSelectedRadicalPresentationR10.constantIso_square]
  simpa only [ConstantSkewSpecialLinearLangR8.constantInclusion,
    ConstantSkewSpecialLinearLangR8.radicalInclusion,
    SpecialLinearSkewStrictFamilyR8.inclusion_zero] using
    (inclusion_projection L (Fin (r+1))
      (ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
      (ConstantSkewSpecialLinearLangR8.radicalFactors L I w b 1 r)
      (fun _=>ConstantSkewSpecialLinearLangR8.radicalInclusion L I p w k b 1 Y C0 0) j).symm

def varyingModelInclusion :
    (∏ᶜ fun j : Fin (r+1)=>strictGroup L I (SpecialLinearSkewStrictFamilyR8.weight I w b v j.val)) ⟶
      ∏ᶜ VaryingSkewSpecialLinearLangR8.ambientFactors L I r :=
  inclusion L (Fin (r+1)) (VaryingSkewSpecialLinearLangR8.ambientFactors L I r)
    (fun j=>strictGroup L I (SpecialLinearSkewStrictFamilyR8.weight I w b v j.val))
    (fun j=>SpecialLinearStrictAlgebraicR8.inclusion L I
      (SpecialLinearSkewStrictFamilyR8.weight I w b v j.val) ≫
        (innerHom L I (C0*(H j.val).val)).hom)

include hv hH0 hstep in
def varyingIso : (∏ᶜ VaryingSkewSpecialLinearLangR8.radicals L I w b 1 r) ≅
    ∏ᶜ (fun j : Fin (r+1)=>strictGroup L I (SpecialLinearSkewStrictFamilyR8.weight I w b v j.val)) :=
  Pi.mapIso (fun j=>SpecialLinearSelectedRadicalPresentationR10.varyingIso
    L I p w k b v hv H Y C0 hH0 hstep j.val j.val)

theorem varying_square :
    (varyingIso L I p w k b v hv H Y C0 hH0 hstep r).hom ≫
      varyingModelInclusion L I w b v H C0 r=
    VaryingSkewSpecialLinearLangR8.radicalInclusion L I p w k b 1 Y C0 r := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,varyingModelInclusion,inclusion_projection,
    ←Category.assoc,varyingIso,Pi.mapIso_hom_π,Category.assoc,
    SpecialLinearSelectedRadicalPresentationR10.varyingIso_square]
  simpa only [VaryingSkewSpecialLinearLangR8.radicalInclusion,
    VaryingSkewSpecialLinearLangR8.inclusions] using
    (inclusion_projection L (Fin (r+1))
      (VaryingSkewSpecialLinearLangR8.ambientFactors L I r)
      (VaryingSkewSpecialLinearLangR8.radicals L I w b 1 r)
      (VaryingSkewSpecialLinearLangR8.inclusions L I p w k b 1 Y C0 r) j).symm

end Feit.SpecialLinearSelectedRadicalProductPresentationR10
