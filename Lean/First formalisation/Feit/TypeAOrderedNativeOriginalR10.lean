import Feit.TypeAOrderedNativeSkewFixedR10
import Feit.TypeAOriginalSkewCoordinatesR10

/-! The SAME native ordered upper group maps to the original finite SL/SU
by C0 conjugation and the existing skew fixed-group equivalence. Its embedded
matrix is exactly C0 times the original zero coordinate times C0 inverse. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedNativeOriginalR10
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

def originalEquiv : rationalGroup L p D false ≃* SpecialLinearGroup (Fin n) F :=
  (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p r n hn k hk b false v E w C0 Y H
    hH0 hstep hwrap D hD).trans
    (TypeAOriginalSkewCoordinatesR10.Linear.originalEquiv L p r k b F n f hq Y hkr)

theorem originalEquiv_matrix (x : rationalGroup L p D false) :
    SpecialLinearGroup.toGL (specialPointEquiv L (Fin n)
      (StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
        (originalEquiv F L p r n hn k hk b v E w C0 Y H hH0 hstep D f hq hkr hwrap hD x)))=
      C0*x.val 0*C0⁻¹ := by
  have he := TypeAOriginalSkewCoordinatesR10.Linear.originalEquiv_coordinate L p r k b F n f hq Y hkr
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p r n hn k hk b false v E w C0 Y H
      hH0 hstep hwrap D hD x)
  exact (congrArg (fun q => SpecialLinearGroup.toGL (specialPointEquiv L (Fin n) q)) he).trans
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

def originalEquiv : rationalGroup L p D false ≃* standardSU F K hquad n :=
  (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p r n hn k hk b true v E w C0 Y H
    hH0 hstep hwrap D hD).trans
    (TypeAOriginalSkewCoordinatesR10.Unitary.originalEquiv L p r k b F K hquad e n f hq Y hkr)

theorem originalEquiv_matrix (x : rationalGroup L p D false) :
    SpecialLinearGroup.toGL (specialPointEquiv L (Fin n)
      (StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
        (originalEquiv F L p r n hn k hk b v E w C0 Y H hH0 hstep D f hq hkr K hquad e hwrap hD x)))=
      C0*x.val 0*C0⁻¹ := by
  have he := TypeAOriginalSkewCoordinatesR10.Unitary.originalEquiv_coordinate L p r k b F K hquad e n f hq Y hkr
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p r n hn k hk b true v E w C0 Y H
      hH0 hstep hwrap D hD x)
  exact (congrArg (fun q => SpecialLinearGroup.toGL (specialPointEquiv L (Fin n) q)) he).trans
    (TypeAOrderedNativeSkewFixedR10.fixedEquiv_coordinate L p r n hn k hk b true v E w C0 Y H
    hH0 hstep hwrap D hD x 0)
end Unitary
end Feit.TypeAOrderedNativeOriginalR10
