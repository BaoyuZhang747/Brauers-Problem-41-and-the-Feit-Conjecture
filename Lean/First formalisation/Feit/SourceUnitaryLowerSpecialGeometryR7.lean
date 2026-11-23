import Feit.SourceUnitaryLowerSpecialGroupPullbackR7
import Feit.CentralizerGroupIsoGeometryR7
import Feit.QuadraticUnitarySubalgebraFaithfulR7

/-! The actual original lower SU group has integral and connected F- and
splitting-field schemes. The split target is the genuine determinant-one
weight centralizer; no direct-product group or Levi claim is inferred. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceUnitaryLowerSpecialGeometryR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7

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
local notation "R" => SourceUnitaryLowerSpecialPointsR7.RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local notation "G" => SourceUnitaryLowerSpecialGroupPullbackR7.pullbackGroup F L d n lam hn hLang K hquad e z hgraph
local notation "E" => SourceUnitaryLowerSpecialGroupPullbackR7.groupIso F L d n lam hn hLang K hquad e z hgraph hDescent

include hDescent

theorem pullback_integral : IsIntegral (G).X.left :=
  CentralizerGroupIsoGeometryR7.special_integral L J W G ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm ⟨0,hn⟩) E

theorem pullback_connected : ConnectedSpace (G).X.left :=
  CentralizerGroupIsoGeometryR7.special_connected L J W G ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm ⟨0,hn⟩) E

theorem rationalRing_domain : IsDomain R := by
  letI : IsDomain S := SpecialLinearCentralizerRetractionR6.specialRing_isDomain L J W ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm ⟨0,hn⟩)
  let e₀ := SourceUnitaryLowerSpecialBaseChangeR7.equiv F L d n lam hn hLang K hquad e z hgraph hDescent
  let f : R →ₐ[F] S := (e₀.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight
  exact Function.Injective.isDomain f
    (e₀.injective.comp (QuadraticUnitarySubalgebraFaithfulR7.includeRight_injective F L R))

theorem original_integral :
    IsIntegral (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀).X.left := by
  letI := rationalRing_domain F L d n lam hn hLang K hquad e z hgraph hDescent
  change IsIntegral (Spec (CommRingCat.of R))
  infer_instance

theorem original_connected :
    ConnectedSpace (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀).X.left := by
  letI := original_integral F L d n lam hn hLang K hquad e z hgraph hDescent
  infer_instance

end Feit.SourceUnitaryLowerSpecialGeometryR7
