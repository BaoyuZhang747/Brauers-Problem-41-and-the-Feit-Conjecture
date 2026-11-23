import Feit.MarkedLinearHCCanonicalValueR6
import Feit.CommonBoundedLinearCommonLevelR6
import Feit.CommonBoundedSourceFourierR6

/-! The marked GL induction polynomial on the ORIGINAL full scalar point
orbit quotient. Original psi, original n! torus, transpose labels and the
actual outside/middle point functions are unchanged. The final theorem is
a pointwise ordinary induction identity, not a coefficient assertion. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearHCOriginalFourierR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open BoundedPermutationOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open ActualSourceScalarLabelsR5 FinitePointPartitionLabelsR6
open FiniteNewtonDeterminantR3 MarkedPointPartitionLabelsR6

private theorem extend_constructed {X : Type*} [Finite X] (f : Equiv.Perm X)
    (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) :
    extend f (labels f P hP)=descend f P hP := by
  funext o
  induction o using Quotient.inductionOn with
  | h x => exact congrFun (points_labels f P hP) x

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "phi" => scalarFrobenius F L
local notation "f" => MulEquiv.toEquiv (torusAutomorphism phi (commonLevel n))
local notation "P" => MarkedScalarLabelsR6.torusLabel L phi (commonLevel n) n lam
local notation "hP" => points_invariant f lam
local notation "ell" => MarkedScalarLabelsR6.outsideRank L phi (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L phi (commonLevel n) n Lambda mu lam
local notation "hell" => MarkedScalarLabelsR6.outsideRank_le L phi (commonLevel n) n Lambda mu lam hdom
local notation "hmid" => MarkedScalarLabelsR6.middleRank_le L phi (commonLevel n) n Lambda mu lam hdom
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

def power (o : Orbits f) (j : ℕ) :
    MvPolynomial (FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L n × Fin n) ℂ :=
  CommonBoundedSourceFourierR6.power F L p psi phi (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (fun d hd => (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype)
    (commonLevel n) (commonLevel_pos n) n o j

def outsideFourier :
    MvPolynomial (FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L n × Fin n) ℂ :=
  ∏o : Orbits f, diagramExpression (power F L p psi n o)
    (descend f (outside P Lambda) (outside_invariant P Lambda f hP) o).transpose

def middleFourier :
    MvPolynomial (FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L n × Fin n) ℂ :=
  ∏o : Orbits f, diagramExpression (power F L p psi n o)
    (descend f (middle P Lambda mu) (middle_invariant P Lambda mu f hP) o).transpose

theorem outside_expression :
    CommonBoundedLinearNumeratorR6.expression F L n ell hell
      (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom) =
      outsideFourier F L p psi n Lambda lam := by
  rw [← CommonBoundedLinearCommonLevelR6.outside_expression_original_level
    F L p psi n Lambda mu lam hdom]
  have he := CommonBoundedSourceFourierR6.product_labelsEquiv F L p psi phi
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (fun d hd => (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype)
    (commonLevel n) (commonLevel_pos n) n ell hell
    (MarkedScalarLabelsR6.outsideLabels L phi (commonLevel n) n Lambda lam)
  refine he.trans ?_
  unfold CommonBoundedSourceFourierR6.product outsideFourier
  apply Finset.prod_congr rfl
  intro o _
  rw [show extend f (MarkedScalarLabelsR6.outsideLabels L phi (commonLevel n) n Lambda lam) =
      descend f (outside P Lambda) (outside_invariant P Lambda f hP) from
    extend_constructed f (outside P Lambda) (outside_invariant P Lambda f hP)]
  rfl

theorem middle_expression :
    CommonBoundedLinearNumeratorR6.expression F L n mid hmid
      (MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom) =
      middleFourier F L p psi n Lambda mu lam := by
  rw [← CommonBoundedLinearCommonLevelR6.middle_expression_original_level
    F L p psi n Lambda mu lam hdom]
  have he := CommonBoundedSourceFourierR6.product_labelsEquiv F L p psi phi
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (fun d hd => (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype)
    (commonLevel n) (commonLevel_pos n) n mid hmid
    (MarkedScalarLabelsR6.middleLabels L phi (commonLevel n) n Lambda mu lam)
  refine he.trans ?_
  unfold CommonBoundedSourceFourierR6.product middleFourier
  apply Finset.prod_congr rfl
  intro o _
  rw [show extend f (MarkedScalarLabelsR6.middleLabels L phi (commonLevel n) n Lambda mu lam) =
      descend f (middle P Lambda mu) (middle_invariant P Lambda mu f hP) from
    extend_constructed f (middle P Lambda mu) (middle_invariant P Lambda mu f hP)]
  rfl

theorem markedVector_val :
    (MarkedLinearHCCanonicalValueR6.markedVector F L p psi n Lambda mu lam hdom).val =
      outsideFourier F L p psi n Lambda lam * middleFourier F L p psi n Lambda mu lam *
        outsideFourier F L p psi n Lambda lam := by
  change CommonBoundedLinearNumeratorR6.expression F L n ell hell _ *
      CommonBoundedLinearNumeratorR6.expression F L n mid hmid _ *
      CommonBoundedLinearNumeratorR6.expression F L n ell hell _ = _
  rw [outside_expression F L p psi n Lambda mu lam hdom,
    middle_expression F L p psi n Lambda mu lam hdom]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)

include hs hHC in
theorem actual_induced_value :
    ∃ V : MultialphabetSymmetricCoordinatesR3.space ℂ
        (FiniteScalarFrobeniusOrbitsR3.linearDegree F L (n := n)) n n,
      V.val = outsideFourier F L p psi n Lambda lam *
        middleFourier F L p psi n Lambda mu lam * outsideFourier F L p psi n Lambda lam ∧
      ∀ g : (Matrix (Fin n) (Fin n) F)ˣ,
        CommonBoundedLinearPrimaryR6.evaluate F L hJordan n n le_rfl h hb V g =
          inducedCharacterFunction
            (MarkedLinearStandardProjectionR6.standardParabolic F ell mid n
              (MarkedScalarLabelsR6.rank_balance L phi (commonLevel n) n Lambda mu lam hdom).symm)
            (fun q => MarkedLinearLeviCharactersR6.factorsCharacter
              h hb hJordan hGL F L p psi n Lambda mu lam hdom
              (MarkedLinearStandardProjectionR6.standardProjection F ell mid n
                (MarkedScalarLabelsR6.rank_balance L phi (commonLevel n) n Lambda mu lam hdom).symm q)) g := by
  refine ⟨MarkedLinearHCCanonicalValueR6.markedVector F L p psi n Lambda mu lam hdom,
    markedVector_val F L p psi n Lambda mu lam hdom, ?_⟩
  intro g
  exact MarkedLinearHCCanonicalValueR6.actual_induced_value
    F L h hb hs hJordan hGL hHC p psi n Lambda mu lam hdom g

end Feit.MarkedLinearHCOriginalFourierR6
