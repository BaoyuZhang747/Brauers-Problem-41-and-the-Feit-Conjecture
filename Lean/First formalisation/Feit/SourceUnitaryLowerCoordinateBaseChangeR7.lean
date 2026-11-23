import Feit.SourceUnitaryLowerCoordinatePointsR7
import Feit.TowerAlgHomRepresentabilityR7

/-! The actual coordinate isomorphism obtained from the genuine natural
lower-unitary point equivalence. Its point and matrix diagrams retain the
original quadratic embedding, source reindexing and SAME Lang solution. -/

noncomputable section
open scoped Classical TensorProduct
namespace Feit.SourceUnitaryLowerCoordinateBaseChangeR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7
open SourceUnitaryLowerCoordinatePointsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "J" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "B₀" => rationalAlgebra F L d n lam hn hLang K e z hgraph
local notation "R₀" => RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "R" => BaseRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => GeneralLinearCentralizerCoordinateR6.CentralizerRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def equiv : R ≃ₐ[L] S :=
  TowerAlgHomRepresentabilityR7.equiv F L R S
    (fun A _ _ _ _ => homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent)
    (fun A B _ _ _ _ _ _ _ _ f g =>
      homEquiv_natural F L d n lam hn hLang K hquad e z hgraph A hDescent B f g)

theorem homEquiv_equiv :
    homEquiv F L d n lam hn hLang K hquad e z hgraph S hDescent
      (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom=AlgHom.id L S := by
  change (homEquiv F L d n lam hn hLang K hquad e z hgraph S hDescent)
    ((homEquiv F L d n lam hn hLang K hquad e z hgraph S hDescent).symm _)=_
  exact Equiv.apply_symm_apply _ _

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : S →ₐ[L] A) :
    homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom)=f := by
  rw [homEquiv_natural,homEquiv_equiv]
  rfl

theorem points_diagram (f : S →ₐ[L] A) :
    pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A
          (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom)))=
    GeneralLinearCentralizerCoordinateR6.toCentralizer L J W f := by
  rw [←homEquiv_points,homEquiv_precompose]

theorem source_coordinates (f : S →ₐ[L] A) :
    SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A
          (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom))).val=
      (GeneralLinearCentralizerCoordinateR6.toCentralizer L J W f).val :=
  congrArg Subtype.val (points_diagram F L d n lam hn hLang K hquad e z hgraph hDescent A f)

theorem matrix_diagram (f : S →ₐ[L] A) :
    QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A
          (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom))).val=
    SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A *
      SourceUnitaryTensorGraphR7.reindexA F L d n lam A
        (GeneralLinearCentralizerCoordinateR6.toCentralizer L J W f).val *
      (SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A)⁻¹ := by
  rw [←SourceUnitaryTensorGraphR7.forward_coordinates F L d n lam hn hLang K hquad e A,
    source_coordinates F L d n lam hn hLang K hquad e z hgraph hDescent A f,
    SourceUnitaryTensorGraphR7.forward_apply F L d n lam hn hLang A]

end Feit.SourceUnitaryLowerCoordinateBaseChangeR7
