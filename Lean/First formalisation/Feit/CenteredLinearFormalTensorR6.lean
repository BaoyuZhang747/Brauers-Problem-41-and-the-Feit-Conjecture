import Feit.TwoAlphabetTensorVectorsR6
import Feit.MultialphabetSelectedTensorR6
import Feit.CenteredScalarPatternProjectionR6
import Feit.CenteredScalarTensorFunctionalR6

/-! The original shifted GL theta functional on a homogeneous formal
two-alphabet numerator is its genuine finite sum of actual fiber tensor
coordinates. Selection of the original fiber degree pattern is proved;
local degree casts are derived from that selection. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.CenteredLinearFormalTensorR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 CenteredScalarCentralizerPairR6
open CenteredLinearPolynomialCoordinatesR6 CenteredScalarFactorNormalizationR6.Linear
open CenteredScalarProductCoordinatesR6.Linear CenteredThetaPolynomialProductR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteScalarFrobeniusOrbitsR3 MultialphabetSelectedTensorR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ dimension lengths)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x ≠ 1)
  (e : Bool ≃ Weight (color lengths s₀))

def alphabets (b : Bool) := fiberOrbit F L lengths s₀ hn x (e b)

include hx in
theorem alphabets_injective : Function.Injective (alphabets F L lengths s₀ hn x e) :=
  (fiberOrbit_injective F L lengths s₀ hn x hx).comp e.injective

theorem alphabet_degree (b : Bool) :
    linearDegree F L (alphabets F L lengths s₀ hn x e b) = 1 :=
  fiberOrbit_degree F L lengths s₀ hn x (e b)

variable (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
  (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) (dimension lengths))

local notation "nn" => dimension lengths
local notation "ww" => linearDegree F L (n := dimension lengths)
local notation "jj" => alphabets F L lengths s₀ hn x e
local notation "hjj" => alphabets_injective F L lengths s₀ hn x hx e
local notation "hwj" => alphabet_degree F L lengths s₀ hn x e
local notation "eps" => (fun (_ : Bool) (i : Fin D) => (-1 : ℂ)^i.val)
local notation "ii" => shiftedIndex F L lengths s₀ hJordan x (1 : productNormal F lengths s₀).val

def selectedFactors (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :=
  reindexedFactors ℂ ww nn nn jj hjj (localDegree D m.val)
    (degree_bound ℂ D nn P hP m) (degree_total ℂ D ww nn jj hwj P hP m)
    ii (fiberOrbit F L lengths s₀ hn x) e (fun _ => rfl)
    (fiberDegree lengths s₀) (fiber_degree F L lengths s₀ hn hJordan x hx 1) hm
    (localVector ℂ nn D eps m.val)

theorem selected_tensor (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    tensorVector ℂ nn D eps ww nn jj hjj hwj P hP m =
      productVector F L lengths s₀ hn hJordan x hx 1
        (selectedFactors F L lengths s₀ hn hJordan x hx e D P hP m hm) := by
  exact product_eq_sparse ℂ ww nn nn jj hjj (localDegree D m.val)
    (degree_bound ℂ D nn P hP m) (degree_total ℂ D ww nn jj hwj P hP m)
    ii (fiberOrbit F L lengths s₀ hn x) (fiberOrbit_injective F L lengths s₀ hn x hx)
    e (fun _ => rfl) (fiberDegree lengths s₀) (fiber_degree F L lengths s₀ hn hJordan x hx 1)
    hm (inactive_degree F L lengths s₀ hn hJordan x 1) (localVector ℂ nn D eps m.val)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hp : ∀ s, 0 < lengths s)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

include hs hdual hGL hmult in
theorem selected_term (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    CenteredScalarGreenFunctionalR6.coefficientFunctional F lengths s₀ p x L hJordan h hb
      (tensorVector ℂ nn D eps ww nn jj hjj hwj P hP m) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F lengths s₀ p x hx).degree : ℂ) *
        ∏ b, CenteredThetaFunctionalComparisonR6.transposeCoefficient h hb ht (Nat.card F)
          nn (fiberDegree lengths s₀ b) (fiber_degree_le F L lengths s₀ hn hJordan x hx 1 b)
          (CenteredFactorPartitionR6.fiberPartition lengths hp s₀ b)
          (selectedFactors F L lengths s₀ hn hJordan x hx e D P hP m hm b) := by
  rw [selected_tensor F L lengths s₀ hn hJordan x hx e D P hP m hm]
  exact CenteredScalarTensorFunctionalR6.Linear.coefficientFunctional_product
    F L lengths s₀ hn hJordan x hx _ p h hb hp ht hs hdual hGL hmult

end Feit.CenteredLinearFormalTensorR6
