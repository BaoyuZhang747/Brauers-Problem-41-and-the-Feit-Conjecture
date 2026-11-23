import Feit.TwoAlphabetTensorVectorsR6
import Feit.MultialphabetSelectedTensorR6
import Feit.CenteredScalarPatternProjectionR6
import Feit.CenteredScalarTensorFunctionalR6

/-! The original shifted GU theta functional on each selected formal
two-alphabet monomial is its actual scalar-fiber tensor value.  All local
degree casts are derived from the exact original pattern; the actual
negative-q normalization and factor signs are retained. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.CenteredUnitaryFormalTensorR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 CenteredUnitaryScalarPairR6
open CenteredUnitaryPolynomialCoordinatesR6 CenteredScalarFactorNormalizationR6.Unitary
open CenteredScalarProductCoordinatesR6.Unitary CenteredThetaPolynomialProductR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteScalarFrobeniusOrbitsR3 MultialphabetSelectedTensorR6
open CenteredUnitaryScalarCentralizerR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (ι : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x ≠ 1)
  (e : Bool ≃ Weight (color lengths s₀))

def alphabets (b : Bool) := fiberOrbit F K hquad L ι lengths s₀ hp x (e b)

include hx in
theorem alphabets_injective : Function.Injective (alphabets F K hquad L ι lengths s₀ hp x e) :=
  (fiberOrbit_injective F K hquad L ι lengths s₀ hp x hx).comp e.injective

theorem alphabet_degree (b : Bool) :
    unitaryDegree F L (alphabets F K hquad L ι lengths s₀ hp x e b) = 1 :=
  fiberOrbit_degree F K hquad L ι lengths s₀ hp x (e b)

variable (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
  (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) (dimension lengths))

local notation "nn" => dimension lengths
local notation "ww" => unitaryDegree F L (n := dimension lengths)
local notation "jj" => alphabets F K hquad L ι lengths s₀ hp x e
local notation "hjj" => alphabets_injective F K hquad L ι lengths s₀ hp x hx e
local notation "hwj" => alphabet_degree F K hquad L ι lengths s₀ hp x e
local notation "eps" => (fun (_ : Bool) (i : Fin D) => (-1 : ℂ)^i.val)
local notation "ii" => shiftedIndex F K hquad L ι lengths s₀ hp hJordan x
  (1 : productNormal F K hquad lengths s₀).val

def selectedFactors (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :=
  reindexedFactors ℂ ww nn nn jj hjj (localDegree D m.val)
    (degree_bound ℂ D nn P hP m) (degree_total ℂ D ww nn jj hwj P hP m)
    ii (fiberOrbit F K hquad L ι lengths s₀ hp x) e (fun _ => rfl)
    (fiberDegree lengths s₀) (fiber_degree F K hquad L ι lengths s₀ hp hJordan x hx 1) hm
    (localVector ℂ nn D eps m.val)

theorem selected_tensor (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    tensorVector ℂ nn D eps ww nn jj hjj hwj P hP m =
      productVector F K hquad L ι lengths s₀ hp hJordan x hx 1
        (selectedFactors F K hquad L ι lengths s₀ hp hJordan x hx e D P hP m hm) := by
  exact product_eq_sparse ℂ ww nn nn jj hjj (localDegree D m.val)
    (degree_bound ℂ D nn P hP m) (degree_total ℂ D ww nn jj hwj P hP m)
    ii (fiberOrbit F K hquad L ι lengths s₀ hp x)
    (fiberOrbit_injective F K hquad L ι lengths s₀ hp x hx)
    e (fun _ => rfl) (fiberDegree lengths s₀) (fiber_degree F K hquad L ι lengths s₀ hp hJordan x hx 1)
    hm (inactive_degree F K hquad L ι lengths s₀ hp hJordan x 1) (localVector ℂ nn D eps m.val)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)

include hs hdual hGU hmult in
theorem selected_term (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional F K hquad lengths s₀ p x hp L ι hJordan h hb
      (tensorVector ℂ nn D eps ww nn jj hjj hwj P hP m) =
      ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
        (∏ b : Weight (color lengths s₀), (-1 : ℂ)^(fiberDegree lengths s₀ b / 2 +
          StaircaseSchurCoefficientR3.statistic (CenteredFactorPartitionR6.fiberPartition lengths hp s₀ b))) *
        ∏ b, CenteredThetaFunctionalComparisonR6.transposeCoefficient h hb ht (-(Nat.card F : ℤ))
          nn (fiberDegree lengths s₀ b) (fiber_degree_le F K hquad L ι lengths s₀ hp hJordan x hx 1 b)
          (CenteredFactorPartitionR6.fiberPartition lengths hp s₀ b)
          (selectedFactors F K hquad L ι lengths s₀ hp hJordan x hx e D P hP m hm b) := by
  rw [selected_tensor F K hquad L ι lengths s₀ hp hJordan x hx e D P hP m hm]
  exact CenteredScalarTensorFunctionalR6.Unitary.coefficientFunctional_product
    F K hquad L ι lengths s₀ hp hJordan x hx _ p h hb ht hs hdual hGU hmult

end Feit.CenteredUnitaryFormalTensorR6
