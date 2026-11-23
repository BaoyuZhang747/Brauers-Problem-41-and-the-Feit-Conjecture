import Feit.TypeAOrderedSkewSchemeR10
import Feit.StandardSpecialSkewFixedPointsR8

/-! Original finite SL/SU coordinates for the literal ordered corrected
product, obtained by composing the existing skew fixed-group equivalence.
The exact scheme power identity is derived from the ordered norm; no fixed
point descent or source power relation is assumed anew. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOriginalSkewCoordinatesR10
open TypeAProductSpecialPointsR10 TypeAOrderedFrameReturnR10
open TypeAOriginalOrderedFrameSquareR10 TypeAPrimeGraphWrapChartsR9
open GroupSchemeFixedPointActionR8 GroupSchemeProductNormalizerR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientProductNaturalityR8
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (r k : ℕ) (b epsilon : Bool)
  (Y : GeneralLinearGroup I L)
local notation "G" => specialScheme L I
local notation "Gs" => (fun _ : Fin (r+1)=>G)
local notation "S" => SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b epsilon Y
local notation "W" => End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y)
local notation "Yw" => wrapInner I L p k (r+1) b epsilon Y
local notation "P" => TypeAProductCorrectedFixedR10.schemeWord L (Fin (r+1)) I p
  (Equiv.symm (TypeAProjectiveDualWordR9.successor r)) (fun _=>k)
  (fun j=>arrowGraph r b epsilon (CycleFactorReversalR9.previous r j))
  (fun _=>1) (targetInner r I L Y Yw)
local notation "Skew" => groupMap L (Fin (r+1)) Gs Gs (predecessor r) (ambientStep L r G S W)

theorem scheme_eq : P=Skew :=
  (TypeAOrderedSkewSchemeR10.scheme_eq L I p r k b epsilon Y).trans
    (groupMap_eq_skew L r G S W).symm

def skewEquiv : fixedPoints L P ≃* fixedPoints L Skew :=
  MulEquiv.subgroupCongr (congrArg (fixedPoints L) (scheme_eq L I p r k b epsilon Y))

theorem skewEquiv_value (x : fixedPoints L P) :
    (skewEquiv L I p r k b epsilon Y x).val=x.val :=
  MulEquiv.subgroupCongr_apply
    (congrArg (fixedPoints L) (scheme_eq L I p r k b epsilon Y)) x

namespace Linear
variable (F : Type) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (n f : ℕ) (hq : Nat.card F=p^f) (Y : GeneralLinearGroup (Fin n) L)
  (hkr : k*(r+1)=f)
local notation "Sig" => SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p k (r+1) b false Y
local notation "Psi" => End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k b 1 Y)
local notation "Dom" => fixedPoints L (TypeAProductCorrectedFixedR10.schemeWord L (Fin (r+1)) (Fin n) p
  (Equiv.symm (TypeAProjectiveDualWordR9.successor r)) (fun _=>k)
  (fun j=>arrowGraph r b false (CycleFactorReversalR9.previous r j)) (fun _=>1)
  (targetInner r (Fin n) L Y (wrapInner (Fin n) L p k (r+1) b false Y)))

def originalEquiv : Dom ≃* SpecialLinearGroup (Fin n) F :=
  (skewEquiv L (Fin n) p r k b false Y).trans
    (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq r Sig Psi
      (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p k (r+1) f hkr b false Y)).symm

theorem originalEquiv_coordinate (x : Dom) :
    StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
      (originalEquiv L p r k b F n f hq Y hkr x)=
      pointProjection L (Fin (r+1)) (fun _=>specialScheme L (Fin n)) 0 x.val := by
  rw [originalEquiv,MulEquiv.trans_apply]
  exact (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv_symm_coordinate F L n p f hq r Sig Psi
    (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p k (r+1) f hkr b false Y)
    (skewEquiv L (Fin n) p r k b false Y x)).trans
      (congrArg (pointProjection L (Fin (r+1)) (fun _=>specialScheme L (Fin n)) 0)
        (skewEquiv_value L (Fin n) p r k b false Y x))
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra F L] [Algebra.IsAlgebraic F L] (hquad : Module.finrank F K=2)
  (e : K→ₐ[F]L) (n f : ℕ) (hq : Nat.card F=p^f) (Y : GeneralLinearGroup (Fin n) L)
  (hkr : k*(r+1)=f)
local notation "Sig" => SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p k (r+1) b true Y
local notation "Psi" => End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k b 1 Y)
local notation "Dom" => fixedPoints L (TypeAProductCorrectedFixedR10.schemeWord L (Fin (r+1)) (Fin n) p
  (Equiv.symm (TypeAProjectiveDualWordR9.successor r)) (fun _=>k)
  (fun j=>arrowGraph r b true (CycleFactorReversalR9.previous r j)) (fun _=>1)
  (targetInner r (Fin n) L Y (wrapInner (Fin n) L p k (r+1) b true Y)))

def originalEquiv : Dom ≃* standardSU F K hquad n :=
  (skewEquiv L (Fin n) p r k b true Y).trans
    (StandardSpecialSkewFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq r Sig Psi
      (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p k (r+1) f hkr b true Y)).symm

theorem originalEquiv_coordinate (x : Dom) :
    StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
      (originalEquiv L p r k b F K hquad e n f hq Y hkr x)=
      pointProjection L (Fin (r+1)) (fun _=>specialScheme L (Fin n)) 0 x.val := by
  rw [originalEquiv,MulEquiv.trans_apply]
  exact (StandardSpecialSkewFixedPointsR8.Unitary.originalEquiv_symm_coordinate F K L hquad e n p f hq r Sig Psi
    (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p k (r+1) f hkr b true Y)
    (skewEquiv L (Fin n) p r k b true Y x)).trans
      (congrArg (pointProjection L (Fin (r+1)) (fun _=>specialScheme L (Fin n)) 0)
        (skewEquiv_value L (Fin n) p r k b true Y x))
end Unitary
end Feit.TypeAOriginalSkewCoordinatesR10
