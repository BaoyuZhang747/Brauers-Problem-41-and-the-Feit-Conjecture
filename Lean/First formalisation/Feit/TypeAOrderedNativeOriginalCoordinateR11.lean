import Feit.TypeAOrderedNativeSkewFixedR10
import Feit.TypeAOriginalSkewCoordinatesR10

/-! Inferred proof-valued coordinate compositions for the SAME native ordered
upper group and the existing original SL/SU maps. Both transparent definitions
are PROOFS and require direct proof, full actual type and whole-module gates.
The literal public originalEquiv formula is a separate consumer. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedNativeOriginalCoordinateR11
open PairedCyclicProductToralDomainR9 TypeAProductSpecialPointsR10
open TypeAOrderedFrameReturnR10 TypeAPrimeGraphWrapChartsR9
open StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (r n : ℕ) (hn : 0<n) (k : ℕ) (hk : 0<k) (b : Bool)
  (v E : Equiv.Perm (Fin n)) (w : Fin n→ℤ)
  (C0 Y : GeneralLinearGroup (Fin n) L) (H : ℕ→GeneralLinearGroup (Fin n) L)
  (hH0 : H 0=1)
  (hstep : ∀j,Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*H j)=
    C0*H (j+1)*permutationUnit L v)
  (D : WordDatum L p r n) (f : ℕ) (hq : Nat.card F=p^f) (hkr : k*(r+1)=f)

namespace Linear
variable (hwrap : C0⁻¹*wrapInner (Fin n) L p k (r+1) b false Y*
    matrixAction L (iterateFrobeniusEquiv L p k) (wrapGraph (r+1) b false) (C0*H r)=
      permutationUnit L (E*(v^r)⁻¹))
  (hD : D.toMatrixData=TypeANormalizedPairedMatrixR10.matrixData L p r n hn k hk
    (arrowGraph r b false) (arrowPermutation r v E) (fun j=>H j.val) w)

def mapped_coordinate (x : rationalGroup L p D false) :=
  let he := TypeAOriginalSkewCoordinatesR10.Linear.originalEquiv_coordinate L p r k b F n f hq Y hkr
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p r n hn k hk b false v E w C0 Y H
      hH0 hstep hwrap D hD x)
  (congrArg (fun q => SpecialLinearGroup.toGL (specialPointEquiv L (Fin n) q)) he).trans
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv_coordinate L p r n hn k hk b false v E w C0 Y H
    hH0 hstep hwrap D hD x 0)
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (hwrap : C0⁻¹*wrapInner (Fin n) L p k (r+1) b true Y*
    matrixAction L (iterateFrobeniusEquiv L p k) (wrapGraph (r+1) b true) (C0*H r)=
      permutationUnit L (E*(v^r)⁻¹))
  (hD : D.toMatrixData=TypeANormalizedPairedMatrixR10.matrixData L p r n hn k hk
    (arrowGraph r b true) (arrowPermutation r v E) (fun j=>H j.val) w)

def mapped_coordinate (x : rationalGroup L p D false) :=
  let he := TypeAOriginalSkewCoordinatesR10.Unitary.originalEquiv_coordinate L p r k b F K hquad e n f hq Y hkr
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p r n hn k hk b true v E w C0 Y H
      hH0 hstep hwrap D hD x)
  (congrArg (fun q => SpecialLinearGroup.toGL (specialPointEquiv L (Fin n) q)) he).trans
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv_coordinate L p r n hn k hk b true v E w C0 Y H
    hH0 hstep hwrap D hD x 0)
end Unitary
end Feit.TypeAOrderedNativeOriginalCoordinateR11
