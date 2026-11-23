import Feit.MarkedUnitaryPureOutsideR6
import Feit.UnitaryPureHCStatementR6
import Feit.MarkedUnitaryStandardReturnsR6
import Feit.InductionTransport

/-! Literal coordinate comparison for the pure marked GU parabolic.
The original marked Levi character, including its genuine rank-zero middle
factor, gives exactly the pure HC inflated character. Actual induction is
transported through the proved rank equalities. No HC or character-comparison
premise is supplied. The same original psi and quadratic embedding remain. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryPureSourceCoordinatesR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryStandardHCR6
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 MarkedScalarLabelsR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def linearRankEquiv {a b : ℕ} (hab : a=b) :
    (Matrix (Fin a) (Fin a) K)ˣ ≃* (Matrix (Fin b) (Fin b) K)ˣ := by
  subst b
  exact MulEquiv.refl _

def parabolicEquiv {l v a b : ℕ} (hla : l=a) (hvb : v=b) :
    standardParabolic F K hquad l v ≃* standardParabolic F K hquad a b := by
  subst a
  subst b
  exact MulEquiv.refl _

theorem parabolicEquiv_val {l v a b : ℕ} (hla : l=a) (hvb : v=b)
    (g : standardParabolic F K hquad l v) :
    (parabolicEquiv F K hquad hla hvb g).val =
      MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad
        (show 2*l+v=2*a+b by omega) g.val := by
  subst a
  subst b
  rfl

theorem parabolic_mem {l v a b : ℕ} (hla : l=a) (hvb : v=b)
    (g : standardGU F K hquad (2*l+v)) :
    MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad
      (show 2*l+v=2*a+b by omega) g ∈ standardParabolic F K hquad a b ↔
        g ∈ standardParabolic F K hquad l v := by
  subst a
  subst b
  rfl

theorem firstFactor_cast {l v a b : ℕ} (hla : l=a) (hvb : v=b)
    (g : standardParabolic F K hquad l v) :
    linearRankEquiv K hla (factorsProjection F K hquad l v g).1 =
      (factorsProjection F K hquad a b (parabolicEquiv F K hquad hla hvb g)).1 := by
  subst a
  subst b
  rfl

theorem induced_cast {l v a b : ℕ} (hla : l=a) (hvb : v=b)
    (chi : standardParabolic F K hquad a b → ℂ)
    (g : standardGU F K hquad (2*l+v)) :
    inducedCharacterFunction (standardParabolic F K hquad l v)
      (fun u => chi (parabolicEquiv F K hquad hla hvb u)) g =
    inducedCharacterFunction (standardParabolic F K hquad a b) chi
      (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad
        (show 2*l+v=2*a+b by omega) g) := by
  subst a
  subst b
  rfl

theorem rankZero_value {v : ℕ} (hv : v=0)
    (chi : Irr (standardGU F K hquad v)) (g : standardGU F K hquad v) : chi g=1 := by
  subst v
  exact RankZeroCharacterFactorsR6.irreducible_value_one _ chi g

variable (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L) (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

theorem lowerCharacter_cast {a b : ℕ} (hab : a=b)
    (alpha : UnitaryPureHCLabelsR6.LowerLabel F K L hquad e a)
    (g : (Matrix (Fin a) (Fin a) K)ˣ) :
    UnitaryPureHCStatementR6.lowerCharacter F K L hquad e h hb hJordan hGL b
      (cast (congrArg (fun r => UnitaryPureHCLabelsR6.LowerLabel F K L hquad e r) hab) alpha)
      (linearRankEquiv K hab g) =
    UnitaryPureHCStatementR6.lowerCharacter F K L hquad e h hb hJordan hGL a alpha g := by
  subst b
  rfl

variable (a : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*a))
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hzero : middleRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam=0)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam
local notation "hla" => MarkedUnitaryPureFoldR6.outsideRank_eq F L a Lambda mu lam hdom hzero
local notation "alpha" => MarkedUnitaryPureFoldR6.outsideLabel F K L hquad e p psi a Lambda mu lam hdom hzero
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi (2*a) Lambda mu lam hdom

theorem inflated_original (g : standardParabolic F K hquad l v) :
    Psi (standardProjection F K hquad l v g) =
      UnitaryPureHCStatementR6.inflated F K L hquad e h hb hJordan hGL a alpha
        (parabolicEquiv F K hquad hla hzero g) := by
  rw [leviCharacter_apply, rankZero_value F K hquad hzero, mul_one,
    UnitaryPureHCStatementR6.inflated_apply,
    MarkedUnitaryPureOutsideR6.outsideLabel_eq_original,
    ← firstFactor_cast F K hquad hla hzero,
    lowerCharacter_cast F K hquad L e h hb hJordan hGL hla]
  rfl

theorem induced_original (g : standardGU F K hquad (2*l+v)) :
    inducedCharacterFunction (standardParabolic F K hquad l v)
      (fun u => Psi (standardProjection F K hquad l v u)) g =
    inducedCharacterFunction (standardParabolic F K hquad a 0)
      (UnitaryPureHCStatementR6.inflated F K L hquad e h hb hJordan hGL a alpha)
      (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad
        (show 2*l+v=2*a+0 by have hh : l=a := hla; omega) g) := by
  have hf := funext (inflated_original F K hquad L e p psi h hb hJordan hGL hGU
    a Lambda mu lam hdom hzero)
  rw [hf]
  exact induced_cast F K hquad hla hzero _ g

end Feit.MarkedUnitaryPureSourceCoordinatesR6
