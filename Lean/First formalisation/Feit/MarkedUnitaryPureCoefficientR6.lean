import Feit.MarkedUnitaryPureFoldR6
import Feit.MarkedUnitaryPureUpperLabelR6
import Feit.MarkedSquareOrbitCoefficientFieldR6
import Feit.UnitaryPureHCStatementR6

/-! The genuine pure GU fold coefficient at the original marked target.
The exact same-psi doubled-torus vector is compared with the already proved
marked polynomial, and rational branching is extended to complex coefficients.
The transposed-domino leg signs remain literal. No HC identity is used. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureCoefficientR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open UnitaryPureHCLabelsR6 MarkedUnitaryPureFoldR6 BoundedPermutationOrbitsR3
open FinitePointPartitionLabelsR6 YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6

private theorem repr_cast {O : Type*} [Fintype O] [DecidableEq O]
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (w : O → ℕ) (n a b : ℕ) (hw : ∀o,0<w o) (he : a=b)
    (v : MultialphabetSymmetricCoordinatesR3.space ℂ w n a)
    (i : MultialphabetSchurBasisR6.Index w n a) :
    (MultialphabetSchurBasisR6.basis h hb ht ℂ w n b hw).repr
      (cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ w n r)) he) v)
      (cast (congrArg (fun r => MultialphabetSchurBasisR6.Index w n r) he) i)=
      (MultialphabetSchurBasisR6.basis h hb ht ℂ w n a hw).repr v i := by
  subst b
  rfl

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)
  (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*l))
  (hdom : RemovableDomino Lambda mu)
  (hzero : MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L)
    (commonLevel (2*l)) (2*l) Lambda mu lam=0)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)

local instance upperFinite : Finite (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance oldFinite : Finite (fixedTorus (inverseFrobenius F L) (level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos (2*l))).to_subtype
local instance squareFinite : Finite (fixedTorus ((inverseFrobenius F L)^2) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance orbitFintype : Fintype (Orbits (upperPermutation F L l)) := Fintype.ofFinite _

local notation "P" => MarkedDoubledTorusFoldR6.pointPartition L (inverseFrobenius F L) (level l) (2*l) lam
local notation "hP" => MarkedDoubledTorusFoldR6.pointPartition_invariant L (inverseFrobenius F L) (level l) (2*l) lam
local notation "hr" => MarkedDoubledTorusFoldR6.pointPartition_rank L (inverseFrobenius F L) (level l) (2*l) lam

include hpieri hmn in
theorem coefficient :
    UnitaryPureHCStatementR6.coefficient F K L hquad e p psi h hb ht l
      (outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero)
      (MarkedUnitaryPureUpperLabelR6.targetIndex F L l lam)=
        ∏o : Orbits (upperPermutation F L l),
          if descend (upperPermutation F L l) P hP o=Lambda ∧ Odd (orbitDegree (upperPermutation F L l) o)
          then (-1:ℂ)^leg Lambda.transpose mu.transpose else 1 := by
  unfold UnitaryPureHCStatementR6.coefficient
  rw [foldVector_eq_marked F K L hquad e p psi l Lambda mu lam hdom hzero]
  unfold markedVector MarkedUnitaryPureUpperLabelR6.targetIndex
  rw [repr_cast h hb ht _ _ _ _ _ hr]
  exact MarkedSquareOrbitCoefficientFieldR6.coefficient (upperPermutation F L l)
    P hP Lambda mu hdom ℂ (2*l) (hr).le h hb ht hpieri hmn

include hpieri hmn in
theorem coefficient_sq :
    (UnitaryPureHCStatementR6.coefficient F K L hquad e p psi h hb ht l
      (outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero)
      (MarkedUnitaryPureUpperLabelR6.targetIndex F L l lam))^2=1 := by
  rw [coefficient F K L hquad e p psi l Lambda mu lam hdom hzero h hb ht hpieri hmn,
    ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro o _
  split_ifs
  · exact YoungDiagramDominoLegR6.sign_sq ℂ
  · simp

end Feit.MarkedUnitaryPureCoefficientR6
