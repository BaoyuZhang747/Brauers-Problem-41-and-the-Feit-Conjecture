import Feit.MarkedUnitaryCommonUpperLabelR6
import Feit.UnitaryCommonSchurScalarActionR6
import Feit.MarkedSquareOrbitCoefficientFieldR6
import Feit.MarkedDoubledMiddleProductR6

/-! The full marked square-orbit vector of an original GU label in any
stable common alphabet has the literal signed target coefficient and
vanishes at every non-fixing scalar target. Middle rank is unrestricted.
Actual point extension, target index and degree comparison are constructed;
no characteristic-map or HC identity is assumed. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryCommonCoefficientR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedSquareOrbitVectorsR6 MultialphabetNormalizedBaseChangeR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open UnitaryCommonSchurLabelsR6 UnitaryCommonSchurScalarActionR6
open YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6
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

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (N n : ℕ) (hn : n≤N) (Lambda mu : YoungDiagram)
  (lam : UnitaryScalarLabels F L n) (hdom : RemovableDomino Lambda mu)
local notation "phi" => inverseFrobenius F L
local notation "f" => permutation F L N
local instance oldFinite : Finite (fixedTorus phi (commonLevel n)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos n)).to_subtype
local notation "P" => SourceScalarCommonLevelPointsR6.pointPartition L phi (commonLevel n)
  (period N) n (factorial_dvd_period N n hn) lam
local notation "hP" => SourceScalarCommonLevelPointsR6.pointPartition_invariant L phi (commonLevel n)
  (period N) n (factorial_dvd_period N n hn) lam
local notation "hr" => MarkedUnitaryCommonUpperLabelR6.point_rank F L N n hn lam
local notation "i" => MarkedUnitaryCommonUpperLabelR6.targetIndex F L N n hn lam

def markedVector : MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree f) N n :=
  cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree f) N r)) hr)
    (MarkedSquareOrbitVectorsR6.vector f P hP Lambda mu ℂ N hdom)

theorem markedVector_val : (markedVector F L N n hn Lambda mu lam hdom).val=
    MarkedSquareOrbitTensorR6.foldedProduct f P hP Lambda mu ℂ N := by
  have cast_val (a b : ℕ) (he : a=b)
      (V : MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree f) N a) :
      (cast (congrArg (fun r => ↥(MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree f) N r)) he) V).val=V.val := by
    subst b
    rfl
  rw [markedVector,cast_val _ _ hr,MarkedSquareOrbitVectorsR6.vector_val]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)

include hpieri hmn in
theorem coefficient :
    (MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree f) N n (orbitDegree_pos f)).repr
      (markedVector F L N n hn Lambda mu lam hdom) i=
        ∏o : Orbits f, if descend f P hP o=Lambda ∧ Odd (orbitDegree f o)
          then (-1:ℂ)^leg Lambda.transpose mu.transpose else 1 := by
  unfold markedVector MarkedUnitaryCommonUpperLabelR6.targetIndex
  rw [repr_cast h hb ht _ _ _ _ _ hr]
  exact MarkedSquareOrbitCoefficientFieldR6.coefficient f P hP Lambda mu hdom ℂ N
    ((hr).trans_le hn) h hb ht hpieri hmn

include hpieri hmn in
theorem coefficient_sq :
    ((MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree f) N n (orbitDegree_pos f)).repr
      (markedVector F L N n hn Lambda mu lam hdom) i)^2=1 := by
  rw [coefficient F L N n hn Lambda mu lam hdom h hb ht hpieri hmn,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro o _
  split_ifs
  · exact YoungDiagramDominoLegR6.sign_sq ℂ
  · simp

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem scalar_coefficient_zero (c : fixedTorus phi 1)
    (hne : labelEquiv F L p psi N n hn (scalarIndex F L p psi N n c i)≠
      labelEquiv F L p psi N n hn i) :
    (MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree f) N n (orbitDegree_pos f)).repr
      (markedVector F L N n hn Lambda mu lam hdom) (scalarIndex F L p psi N n c i)=0 := by
  have hfull : (descend f P hP)∘(scalarPermutation F L p psi N c).symm≠descend f P hP := by
    intro hfix
    apply hne
    apply congrArg (labelEquiv F L p psi N n hn)
    exact index_cast_fixed f P hP N n hr ((hr).trans_le hn)
      (scalarPermutation F L p psi N c) (scalarPermutation_degree F L p psi N c) hfix
  exact coefficient_cast_zero f P hP Lambda mu hdom N n hr ((hr).trans_le hn) h hb ht
    (scalarPermutation F L p psi N c) (scalarPermutation_degree F L p psi N c) hfull

end Feit.MarkedUnitaryCommonCoefficientR6
