import Feit.TypeANativeProductFixedR10
import Feit.TypeAProductConjugateFixedR10

/-! Actual native upper fixed matrices pass to the original corrected
product by the SAME C0 conjugation. The local residual equations are the
matrix equations supplied by the selected source-frame construction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeConjugateFixedR10
open PairedCyclicProductToralDomainR9 TypeAProductSpecialPointsR10
open GroupSchemeProductNormalizerR8
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] {r n : ℕ} (D : WordDatum L p r n)
  (C : MatrixGL L n)
local notation "s" => Equiv.symm (next r)
local notation "K" => (fun j=>D.step (s j))
local notation "B" => (fun j=>D.graph (s j))
local notation "E" => (fun j=>D.permutation (s j))
local notation "R" => (fun j=>D.primalInner (s j))

def fixedEquiv (Y : Index r→MatrixGL L n)
    (hres : ∀j,C⁻¹*Y j*StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p (D.step (Equiv.symm (next r) j)))
      (D.graph (Equiv.symm (next r) j)) C=
      D.primalInner (Equiv.symm (next r) j)*
        MatrixPermutationConjugationR3.permutationUnit L (D.permutation (Equiv.symm (next r) j))) : rationalGroup L p D false ≃*
    GroupSchemeFixedPointActionR8.fixedPoints L
      (TypeAProductCorrectedFixedR10.schemeWord L (Index r) (Fin n) p s K B (fun _=>1) Y) :=
  (MulEquiv.subgroupCongr (TypeANativeProductFixedR10.upper_eq L p D)).trans
    (TypeAProductConjugateFixedR10.fixedEquiv L (Index r) (Fin n) C p s K B E Y R hres)

theorem fixedEquiv_coordinate (Y : Index r→MatrixGL L n)
    (hres : ∀j,C⁻¹*Y j*StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p (D.step (Equiv.symm (next r) j)))
      (D.graph (Equiv.symm (next r) j)) C=
      D.primalInner (Equiv.symm (next r) j)*
        MatrixPermutationConjugationR3.permutationUnit L (D.permutation (Equiv.symm (next r) j)))
    (x : rationalGroup L p D false) (j : Index r) :
    SpecialLinearGroup.toGL (specialPointEquiv L (Fin n)
      (pointProjection L (Index r) (fun _=>specialScheme L (Fin n)) j
        (fixedEquiv L p D C Y hres x).val))=C*x.val j*C⁻¹ :=
  TypeAProductConjugateFixedR10.fixedEquiv_coordinate L (Index r) (Fin n) C p s K B E Y R hres
    (MulEquiv.subgroupCongr (TypeANativeProductFixedR10.upper_eq L p D) x) j

end Feit.TypeANativeConjugateFixedR10
