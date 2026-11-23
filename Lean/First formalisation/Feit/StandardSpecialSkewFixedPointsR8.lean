import Feit.StandardSpecialSchemeCoordinatesR8
import Feit.HomogeneousSkewFixedPointsR8

/-! The actual original finite SL/SU is the full fixed group of the
categorical skew product. The inverse is coordinate zero, with the same
coefficient embedding and literal forward-power tuple. The exact scheme
power relation remains visible until the original source word supplies it. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardSpecialSkewFixedPointsR8
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeProductNormalizerR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousSkewLangTranslationR8
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

namespace Linear
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n p f : ℕ)
  [Fact p.Prime] [CharP L p] (hq : Nat.card F=p^f)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
variable (r : ℕ)
  (sigma : Aut (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)))
  (psi : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)))
  (hpower : (psi^(r+1) : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)))=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫ sigma.hom)
local notation "Gs" => (fun _ : Fin (r+1)=>G)
local notation "Skew" => groupMap L (Fin (r+1)) Gs Gs (predecessor r) (ambientStep L r G sigma psi)

def originalEquiv : SpecialLinearGroup (Fin n) F ≃* fixedPoints L Skew :=
  (StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv F L n p f hq).trans
    (HomogeneousSkewFixedPointsR8.fixedIso L r G sigma psi Fscheme hpower)

theorem originalEquiv_val (g : SpecialLinearGroup (Fin n) F) :
    (originalEquiv F L n p f hq r sigma psi hpower g).val=pointTuple L r G psi (eta g) := rfl

theorem originalEquiv_coordinate (g : SpecialLinearGroup (Fin n) F) (i : Fin (r+1)) :
    pointProjection L (Fin (r+1)) Gs i (originalEquiv F L n p f hq r sigma psi hpower g).val=
      eta g ≫ (psi^i.val : End G).hom.hom :=
  pointTuple_coordinate L r G psi (eta g) i

theorem originalEquiv_first (g : SpecialLinearGroup (Fin n) F) :
    pointProjection L (Fin (r+1)) Gs 0 (originalEquiv F L n p f hq r sigma psi hpower g).val=eta g :=
  pointTuple_zero L r G psi (eta g)

theorem originalEquiv_symm_coordinate (x : fixedPoints L Skew) :
    eta ((originalEquiv F L n p f hq r sigma psi hpower).symm x)=
      pointProjection L (Fin (r+1)) Gs 0 x.val := by
  change ((StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv F L n p f hq)
    ((StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv F L n p f hq).symm
      ((HomogeneousSkewFixedPointsR8.fixedIso L r G sigma psi Fscheme hpower).symm x))).val=_
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem originalEquiv_inclusion :
    (inclusion L Skew).comp (originalEquiv F L n p f hq r sigma psi hpower).toMonoidHom=
      (pointTuple L r G psi).comp eta := rfl
end Linear

namespace Unitary
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L] [IsAlgClosed L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L) (n p f : ℕ)
  [Fact p.Prime] [CharP L p] (hq : Nat.card F=p^f)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
variable (r : ℕ)
  (sigma : Aut (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)))
  (psi : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)))
  (hpower : (psi^(r+1) : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)))=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫ sigma.hom)
local notation "Gs" => (fun _ : Fin (r+1)=>G)
local notation "Skew" => groupMap L (Fin (r+1)) Gs Gs (predecessor r) (ambientStep L r G sigma psi)

def originalEquiv : standardSU F K hquad n ≃* fixedPoints L Skew :=
  (StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq).trans
    (HomogeneousSkewFixedPointsR8.fixedIso L r G sigma psi Fscheme hpower)

theorem originalEquiv_val (g : standardSU F K hquad n) :
    (originalEquiv F K L hquad e n p f hq r sigma psi hpower g).val=pointTuple L r G psi (eta g) := rfl

theorem originalEquiv_coordinate (g : standardSU F K hquad n) (i : Fin (r+1)) :
    pointProjection L (Fin (r+1)) Gs i (originalEquiv F K L hquad e n p f hq r sigma psi hpower g).val=
      eta g ≫ (psi^i.val : End G).hom.hom :=
  pointTuple_coordinate L r G psi (eta g) i

theorem originalEquiv_first (g : standardSU F K hquad n) :
    pointProjection L (Fin (r+1)) Gs 0 (originalEquiv F K L hquad e n p f hq r sigma psi hpower g).val=eta g :=
  pointTuple_zero L r G psi (eta g)

theorem originalEquiv_symm_coordinate (x : fixedPoints L Skew) :
    eta ((originalEquiv F K L hquad e n p f hq r sigma psi hpower).symm x)=
      pointProjection L (Fin (r+1)) Gs 0 x.val := by
  change ((StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq)
    ((StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq).symm
      ((HomogeneousSkewFixedPointsR8.fixedIso L r G sigma psi Fscheme hpower).symm x))).val=_
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem originalEquiv_inclusion :
    (inclusion L Skew).comp (originalEquiv F K L hquad e n p f hq r sigma psi hpower).toMonoidHom=
      (pointTuple L r G psi).comp eta := rfl
end Unitary

end Feit.StandardSpecialSkewFixedPointsR8
