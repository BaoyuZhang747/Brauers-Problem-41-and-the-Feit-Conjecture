import Feit.SourceLinearGroupPullbackR7
import Feit.CentralizerGroupIsoGeometryR7
import Feit.QuadraticUnitarySubalgebraFaithfulR7

/-! Actual original linear lower-group geometry through its SAME-h group
base change. The determinant-one F-coordinate ring is a domain by faithful
scalar extension into the proved split special-centralizer domain. This
proves integrality and connectedness, without asserting Levi recognition. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Matrix
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearBlockGeometryR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceLinearRationalAlgebraR7 SourceLinearLangChoiceR6 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L (Fin n))
variable (w : ScalarLabelProjectiveCentralizerR6.Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀ i j,
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "W" => standardWeights F L d n lam w
local notation "B₀" => algebra F L d n lam hn hLang w
local notation "R" => MatrixSubalgebraSpecialCoordinateR7.SpecialRing F (Fin n) B₀
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L (Fin n) W

local instance rationalCommRing : CommRing R :=
  inferInstanceAs (CommRing (MatrixSubalgebraUnitCoordinateR7.UnitRing F (Fin n) B₀ ⧸
    MatrixSubalgebraSpecialCoordinateR7.determinantIdeal F (Fin n) B₀))

local instance baseCommRing : CommRing (L ⊗[F] R) :=
  inferInstanceAs (CommRing (L ⊗[F] R))

def blockGroupIso : SourceLinearGroupPullbackR7.unitPullback F L d n lam hn hLang w ≅
    GeneralLinearCentralizerProductSchemeR6.blockProductGroup L (Fin n) W :=
  CentralizerGroupIsoGeometryR7.blockGroupIso L (Fin n) W _
    (SourceLinearGroupPullbackR7.unitIso F L d n lam hn hLang hDescent w hw)

include hDescent hw

theorem special_pullback_integral :
    IsIntegral (SourceLinearGroupPullbackR7.specialPullback F L d n lam hn hLang w).X.left :=
  CentralizerGroupIsoGeometryR7.special_integral L (Fin n) W _ ⟨0,hn⟩
    (SourceLinearGroupPullbackR7.specialIso F L d n lam hn hLang hDescent w hw)

theorem special_pullback_connected :
    ConnectedSpace (SourceLinearGroupPullbackR7.specialPullback F L d n lam hn hLang w).X.left :=
  CentralizerGroupIsoGeometryR7.special_connected L (Fin n) W _ ⟨0,hn⟩
    (SourceLinearGroupPullbackR7.specialIso F L d n lam hn hLang hDescent w hw)

theorem specialRing_domain : IsDomain R := by
  letI : IsDomain S := SpecialLinearCentralizerRetractionR6.specialRing_isDomain L (Fin n) W ⟨0,hn⟩
  let e₀ : L ⊗[F] R ≃ₐ[L] S := ConjugateWeightSpecialBaseChangeR7.equiv F L (Fin n) W
    (conjugator F L d n lam hn hLang)
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang) hDescent
  let f : R →+* S := e₀.toRingHom.comp
    (Algebra.TensorProduct.includeRight : R →ₐ[F] L ⊗[F] R).toRingHom
  exact Function.Injective.isDomain f
    (e₀.injective.comp (QuadraticUnitarySubalgebraFaithfulR7.includeRight_injective F L R))

theorem original_special_integral :
    IsIntegral (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) B₀).X.left := by
  letI : IsDomain R := specialRing_domain F L d n lam hn hLang hDescent w hw
  change IsIntegral (Spec (CommRingCat.of R))
  infer_instance

theorem original_special_connected :
    ConnectedSpace (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) B₀).X.left := by
  letI := original_special_integral F L d n lam hn hLang hDescent w hw
  infer_instance

omit hw

theorem orbit_special_connected :
    ConnectedSpace (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n)
      (algebra F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).X.left :=
  original_special_connected F L d n lam hn hLang hDescent _
    (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam)

theorem graph_special_connected (z : Lˣ)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) :
    ConnectedSpace (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n)
      (algebra F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z hgraph))).X.left :=
  original_special_connected F L d n lam hn hLang hDescent _
    (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z hgraph)

end Feit.SourceLinearBlockGeometryR7
