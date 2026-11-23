import Feit.MarkedUnitaryCommonCoefficientR6
import Feit.UnitaryCommonLabelRankCastR6
import Feit.UnitaryCommonCharacterCoordinatesR6

/-! The original marked GU label and genuine marked vector at the actual
paired-block rank. The equality of ranks is the proved marked balance,
and every degree cast, original target label and scalar target is derived.
No character, coefficient, or HC comparison is an assumption. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryMixedCoefficientR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonSchurScalarActionR6
open UnitaryCommonCharacterCoordinatesR6 FiniteTorusDualLabelsR3
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCharacterFourierR3 MarkedScalarLabelsR6

private theorem cast_val {O : Type*} (w : O → ℕ) (N a b : ℕ) (he : a=b)
    (V : MultialphabetSymmetricCoordinatesR3.space ℂ w N a) :
    (cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ w N r)) he) V).val=V.val := by
  subst b
  rfl

private theorem repr_cast (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (N a b : ℕ) (he : a=b) (V : Space F L N a) (i : Index F L N a) :
    (basis F L h hb ht N b).repr
      (cast (congrArg (fun r => ↥(Space F L N r)) he) V)
      (cast (congrArg (Index F L N) he) i)=
        (basis F L h hb ht N a).repr V i := by
  subst b
  rfl

private theorem scalarIndex_cast (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p) (N a b : ℕ) (he : a=b)
    (c : fixedTorus (inverseFrobenius F L) 1) (i : Index F L N a) :
    scalarIndex F L p psi N b c (cast (congrArg (Index F L N) he) i)=
      cast (congrArg (Index F L N) he) (scalarIndex F L p psi N a c i) := by
  subst b
  rfl

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
local notation "phi" => inverseFrobenius F L
local notation "l" => outsideRank L phi (commonLevel n) n Lambda lam
local notation "v" => middleRank L phi (commonLevel n) n Lambda mu lam
local notation "N" => 2*l+v
local notation "balance" => rank_balance L phi (commonLevel n) n Lambda mu lam hdom
local notation "hn" => (le_of_eq balance)

def upperIndex : Index F L N N :=
  cast (congrArg (Index F L N) balance)
    (MarkedUnitaryCommonUpperLabelR6.targetIndex F L N n hn lam)

def markedVector : Space F L N N :=
  cast (congrArg (fun r => ↥(Space F L N r)) balance)
    (MarkedUnitaryCommonCoefficientR6.markedVector F L N n hn Lambda mu lam hdom)

theorem markedVector_val :
    (markedVector F L n Lambda mu lam hdom).val=
      (MarkedUnitaryCommonCoefficientR6.markedVector F L N n hn Lambda mu lam hdom).val := by
  exact cast_val _ _ _ _ balance _

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem upperIndex_label :
    labelEquiv F L p psi N N le_rfl (upperIndex F L n Lambda mu lam hdom)=
      cast (congrArg (UnitaryLabels F L) balance) (unitaryLabelsEquiv F L p psi n lam) := by
  unfold upperIndex
  rw [UnitaryCommonLabelRankCastR6.labelEquiv_cast F L p psi N n N hn le_rfl balance,
    MarkedUnitaryCommonUpperLabelR6.labelEquiv_target]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

theorem coefficient_sq
    (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
    (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput) :
    ((basis F L h hb ht N N).repr (markedVector F L n Lambda mu lam hdom)
      (upperIndex F L n Lambda mu lam hdom))^2=1 := by
  unfold markedVector upperIndex
  rw [repr_cast F L h hb ht N n N balance]
  exact MarkedUnitaryCommonCoefficientR6.coefficient_sq F L N n hn Lambda mu lam hdom h hb ht hpieri hmn

theorem scalar_coefficient_zero (c : fixedTorus phi 1)
    (hne : labelEquiv F L p psi N N le_rfl
        (scalarIndex F L p psi N N c (upperIndex F L n Lambda mu lam hdom))≠
      labelEquiv F L p psi N N le_rfl (upperIndex F L n Lambda mu lam hdom)) :
    (basis F L h hb ht N N).repr (markedVector F L n Lambda mu lam hdom)
      (scalarIndex F L p psi N N c (upperIndex F L n Lambda mu lam hdom))=0 := by
  have he : labelEquiv F L p psi N n hn
      (scalarIndex F L p psi N n c (MarkedUnitaryCommonUpperLabelR6.targetIndex F L N n hn lam))≠
      labelEquiv F L p psi N n hn (MarkedUnitaryCommonUpperLabelR6.targetIndex F L N n hn lam) := by
    intro hh
    apply hne
    unfold upperIndex
    rw [scalarIndex_cast F L p psi N n N balance,
      UnitaryCommonLabelRankCastR6.labelEquiv_cast F L p psi N n N hn le_rfl balance,
      UnitaryCommonLabelRankCastR6.labelEquiv_cast F L p psi N n N hn le_rfl balance,hh]
  unfold markedVector upperIndex
  rw [scalarIndex_cast F L p psi N n N balance,repr_cast F L h hb ht N n N balance]
  exact MarkedUnitaryCommonCoefficientR6.scalar_coefficient_zero F L N n hn Lambda mu lam hdom
    h hb ht p psi c he

end Feit.MarkedUnitaryMixedCoefficientR6
