import Feit.MarkedUnitaryPureCoefficientR6
import Feit.UnitaryPureHCScalarActionR6

/-! Vanishing of the literal complex pure marked fold coefficient at every
scalar-permuted target whose original upper label changes. All degree casts
and the actual doubled-torus target are derived; no coefficient input. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureTwistCoefficientR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedSquareOrbitVectorsR6 MultialphabetNormalizedBaseChangeR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open UnitaryPureHCLabelsR6 MarkedUnitaryPureFoldR6 UnitaryPureHCScalarActionR6
open YoungDiagramRemovableDominoR6

section Generic
variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance genericOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

private theorem index_cast_fixed (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
    (n N : ℕ) (hr : rank f P hP=N) (hn : rank f P hP≤n)
    (e : Equiv.Perm (Orbits f)) (he : ∀o,orbitDegree f (e o)=orbitDegree f o)
    (hfix : (descend f P hP)∘e.symm=descend f P hP) :
    MultialphabetPermutationR6.indexMap (orbitDegree f) n N e he
      (cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) n r) hr)
        (targetIndex f P hP n hn))=
      cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) n r) hr)
        (targetIndex f P hP n hn) := by
  subst N
  apply MultialphabetIndexRestrictionR6.labels_injective (orbitDegree f) n (rank f P hP)
  funext o
  change labels (orbitDegree f) n (rank f P hP) (targetIndex f P hP n hn) (e.symm o)=
    labels (orbitDegree f) n (rank f P hP) (targetIndex f P hP n hn) o
  rw [MarkedSquareOrbitTwistR6.targetIndex_labels,MarkedSquareOrbitTwistR6.targetIndex_labels]
  exact congrArg YoungDiagram.transpose (congrFun hfix o)

private theorem coefficient_cast_zero
    (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) (Lambda mu : YoungDiagram)
    (hdom : RemovableDomino Lambda mu) (n N : ℕ)
    (hr : rank f P hP=N) (hn : rank f P hP≤n)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (e : Equiv.Perm (Orbits f)) (he : ∀o,orbitDegree f (e o)=orbitDegree f o)
    (hne : (descend f P hP)∘e.symm≠descend f P hP) :
    (MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree f) n N (orbitDegree_pos f)).repr
      (cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree f) n r)) hr)
        (vector f P hP Lambda mu ℂ n hdom))
      (MultialphabetPermutationR6.indexMap (orbitDegree f) n N e he
        (cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) n r) hr)
          (targetIndex f P hP n hn)))=0 := by
  subst N
  exact MarkedSquareOrbitCoefficientFieldR6.coefficient_eq_zero f P hP Lambda mu hdom ℂ n hn
    h hb ht e he hne
end Generic

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (emb : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)
  (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*l))
  (hdom : RemovableDomino Lambda mu)
  (hzero : MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L)
    (commonLevel (2*l)) (2*l) Lambda mu lam=0)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

local notation "phi" => inverseFrobenius F L
local notation "f" => upperPermutation F L l
local instance newFinite : Finite (fixedTorus phi (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance oldFinite : Finite (fixedTorus phi (level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos (2*l))).to_subtype
local instance squareFinite : Finite (fixedTorus (phi^2) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local notation "P" => MarkedDoubledTorusFoldR6.pointPartition L phi (level l) (2*l) lam
local notation "hP" => MarkedDoubledTorusFoldR6.pointPartition_invariant L phi (level l) (2*l) lam
local notation "hr" => MarkedDoubledTorusFoldR6.pointPartition_rank L phi (level l) (2*l) lam
local notation "i" => MarkedUnitaryPureUpperLabelR6.targetIndex F L l lam

theorem scalar_coefficient_zero (c : fixedTorus phi 1)
    (hne : upperLabel F L p psi l (scalarIndex F L p psi l c i)≠upperLabel F L p psi l i) :
    UnitaryPureHCStatementR6.coefficient F K L hquad emb p psi h hb ht l
      (outsideLabel F K L hquad emb p psi l Lambda mu lam hdom hzero)
      (scalarIndex F L p psi l c i)=0 := by
  have hfull : (descend f P hP)∘(scalarPermutation F L p psi l c).symm≠descend f P hP := by
    intro hfix
    apply hne
    apply congrArg (upperLabel F L p psi l)
    exact index_cast_fixed f P hP (2*l) (2*l) hr (hr).le
      (scalarPermutation F L p psi l c) (scalarPermutation_degree F L p psi l c) hfix
  unfold UnitaryPureHCStatementR6.coefficient
  rw [foldVector_eq_marked F K L hquad emb p psi l Lambda mu lam hdom hzero]
  exact coefficient_cast_zero f P hP Lambda mu hdom (2*l) (2*l) hr (hr).le h hb ht
    (scalarPermutation F L p psi l c) (scalarPermutation_degree F L p psi l c) hfull

end Feit.MarkedUnitaryPureTwistCoefficientR6
