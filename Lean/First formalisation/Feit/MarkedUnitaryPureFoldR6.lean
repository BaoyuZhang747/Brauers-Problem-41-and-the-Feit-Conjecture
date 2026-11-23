import Feit.MarkedDoubledTorusFoldR6
import Feit.UnitaryPureHCLabelsR6

/-! Original same-psi marked outside labels in the genuine pure unitary
fold. The fixed quadratic embedding supplies the lower Frobenius and the
own-rank norm equivalence. All inverse label transports cancel explicitly.
When the actual middle rank is zero, the resulting fold vector is exactly
the existing marked square-orbit vector in the doubled-period alphabets.
No pure-HC statement, character sign simplification or coefficient is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureFoldR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 QuadraticScalarFrobeniusR6 QuadraticFiniteFieldTraceOneR2
open ActualSourceScalarLabelsR5 UnitaryPureHCLabelsR6
open BoundedPermutationOrbitsR3 YoungDiagramRemovableDominoR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)

local instance upperFinite : Finite (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance oldFinite : Finite (fixedTorus (inverseFrobenius F L) (level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos (2*l))).to_subtype
local instance squareFinite : Finite (fixedTorus ((inverseFrobenius F L)^2) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance quadraticFinite : Finite (fixedTorus (frobenius F K L hquad e) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.quadraticFiniteTorus F K L hquad e (2*l)
local instance orbitFintype : Fintype (Orbits (upperPermutation F L l)) := Fintype.ofFinite _

/-- The actual own-rank dual label of any scalar outside parameter. -/
def ofScalar (A : ScalarLabels L ((inverseFrobenius F L)^2) (level l) l) :
    LowerLabel F K L hquad e l := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite (fixedTorus (scalarFrobenius K L) (level l)) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L _ (commonLevel_pos (2*l))).to_subtype
  exact (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv K L l (level l)
    (commonLevel_pos (2*l)) (Nat.factorial_dvd_factorial (by omega))).symm
    (labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
      (linear_power K L) (linear_cast_zero K L) (level l) (commonLevel_pos (2*l)) l
      (transportLabels _ _ (square_eq F K L hquad e) (level l) l A))

theorem lowerScalar_ofScalar
    (A : ScalarLabels L ((inverseFrobenius F L)^2) (level l) l) :
    lowerScalar F K L hquad e p psi l (ofScalar F K L hquad e p psi l A)=A := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite (fixedTorus (scalarFrobenius K L) (level l)) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L _ (commonLevel_pos (2*l))).to_subtype
  unfold lowerScalar lowerAt ofScalar
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  apply ScalarLabelPointExtensionR6.pointLabel_injective L ((inverseFrobenius F L)^2) (level l) l
  rw [transportLabels_point,transportLabels_point]

variable (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*l))
  (hdom : RemovableDomino Lambda mu)
  (hzero : MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L) (level l) (2*l) Lambda mu lam=0)

include hdom hzero in
theorem outsideRank_eq :
    MarkedScalarLabelsR6.outsideRank L (inverseFrobenius F L) (level l) (2*l) Lambda lam=l := by
  have hh := MarkedScalarLabelsR6.rank_balance L (inverseFrobenius F L) (level l) (2*l)
    Lambda mu lam hdom
  omega

def outsideScalar : ScalarLabels L ((inverseFrobenius F L)^2) (level l) l :=
  cast (congrArg (fun r => ScalarLabels L ((inverseFrobenius F L)^2) (level l) r)
    (outsideRank_eq F L l Lambda mu lam hdom hzero)) (
    MarkedSquaredScalarLabelsR6.outsideLabels L (inverseFrobenius F L) (level l) (2*l) Lambda lam)

def outsideLabel : LowerLabel F K L hquad e l :=
  ofScalar F K L hquad e p psi l (outsideScalar F L l Lambda mu lam hdom hzero)

theorem lowerScalar_outsideLabel :
    lowerScalar F K L hquad e p psi l (outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero)=
      outsideScalar F L l Lambda mu lam hdom hzero :=
  lowerScalar_ofScalar F K L hquad e p psi l _

local notation "P" => MarkedDoubledTorusFoldR6.pointPartition L (inverseFrobenius F L) (level l) (2*l) lam
local notation "hP" => MarkedDoubledTorusFoldR6.pointPartition_invariant L (inverseFrobenius F L) (level l) (2*l) lam

include hdom hzero in
theorem outside_orbitPartition :
    SourceSquareOrbitLabelsR6.orbitPartition L (inverseFrobenius F L) (level l) l
      (outsideScalar F L l Lambda mu lam hdom hzero)=
        MarkedPureSquareOrbitR6.outsideOrbit (upperPermutation F L l) P hP Lambda := by
  have cast_orbit (a b : ℕ) (he : a=b)
      (A : ScalarLabels L ((inverseFrobenius F L)^2) (level l) a) :
      SourceSquareOrbitLabelsR6.orbitPartition L (inverseFrobenius F L) (level l) b (cast (congrArg (fun r => ScalarLabels L ((inverseFrobenius F L)^2) (level l) r) he) A)=
        SourceSquareOrbitLabelsR6.orbitPartition L (inverseFrobenius F L) (level l) a A := by
    subst b
    rfl
  unfold outsideScalar
  rw [cast_orbit _ _ (outsideRank_eq F L l Lambda mu lam hdom hzero)]
  exact MarkedDoubledTorusFoldR6.outside_orbitPartition L (inverseFrobenius F L) (level l) (2*l)
    lam Lambda mu hdom

include hdom hzero in
theorem foldVector_value :
    (foldVector F K L hquad e p psi l (outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero)).val=
      MarkedSquareOrbitTensorR6.foldedProduct (upperPermutation F L l) P hP Lambda mu ℂ (2*l) := by
  rw [foldVector_val,lowerScalar_outsideLabel,outside_orbitPartition]
  exact MarkedPureSquareOrbitR6.polynomial_eq _ _ _ Lambda mu
    (MarkedDoubledTorusFoldR6.middle_zero L (inverseFrobenius F L) (level l) (2*l)
      lam Lambda mu hdom hzero) ℂ (2*l)

def markedVector : MultialphabetSymmetricCoordinatesR3.space ℂ
    (orbitDegree (upperPermutation F L l)) (2*l) (2*l) :=
  cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ
    (orbitDegree (upperPermutation F L l)) (2*l) r))
    (MarkedDoubledTorusFoldR6.pointPartition_rank L (inverseFrobenius F L) (level l) (2*l) lam))
    (MarkedSquareOrbitVectorsR6.vector (upperPermutation F L l) P hP Lambda mu ℂ (2*l) hdom)

theorem markedVector_val : (markedVector F L l Lambda mu lam hdom).val=
    MarkedSquareOrbitTensorR6.foldedProduct (upperPermutation F L l) P hP Lambda mu ℂ (2*l) := by
  have cast_val (a b : ℕ) (he : a=b)
      (V : MultialphabetSymmetricCoordinatesR3.space ℂ
        (orbitDegree (upperPermutation F L l)) (2*l) a) :
      (cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ
        (orbitDegree (upperPermutation F L l)) (2*l) r)) he) V).val=V.val := by
    subst b
    rfl
  unfold markedVector
  rw [cast_val _ _ (MarkedDoubledTorusFoldR6.pointPartition_rank L (inverseFrobenius F L)
    (level l) (2*l) lam),MarkedSquareOrbitVectorsR6.vector_val]

include hzero in
theorem foldVector_eq_marked :
    foldVector F K L hquad e p psi l (outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero)=
      markedVector F L l Lambda mu lam hdom := by
  apply Subtype.ext
  exact (foldVector_value F K L hquad e p psi l Lambda mu lam hdom hzero).trans
    (markedVector_val F L l Lambda mu lam hdom).symm

end Feit.MarkedUnitaryPureFoldR6
