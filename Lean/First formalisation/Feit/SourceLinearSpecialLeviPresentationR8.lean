import Feit.ConjugateWeightSpecialPresentationR8
import Feit.SourceLinearGroupPullbackR7

/-! Original linear-source determinant-one block presentations. Both the
whole-scalar-orbit and graph-selected weights are the original proved
balanced weights. The actual rational F-subgroup, inclusion, standard
index and SAME chosen Lang matrix are retained without new hypotheses. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpecialLeviPresentationR8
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
local notation "J" => Index L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam

theorem standardWeights_sum (w : J → ℤ) :
    ∑i,standardWeights F L d n lam w i=∑i,w i :=
  (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm.sum_comp w

def presentation (w : J → ℤ) (hw : ∀i j,w (E i)=w (E j) ↔ w i=w j)
    (hbalanced : ∑i,w i=0) :
    ClassicalSpecialLinearLeviPresentationR7.Presentation F L (Fin n)
      (standardWeights F L d n lam w)
      (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (algebra F L d n lam hn hLang w))
      (SpecialLinearCentralizerSchemeR6.specialGroup F (Fin n) (fun _=>0))
      (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (algebra F L d n lam hn hLang w)) :=
  ConjugateWeightSpecialPresentationR8.presentation F L (Fin n)
    (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang)
    hDescent (by simpa only [Fintype.card_fin] using hn)
    ((standardWeights_sum F L d n lam w).trans hbalanced)

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

def orbitPresentation :
    ClassicalSpecialLinearLeviPresentationR7.Presentation F L (Fin n)
      (standardWeights F L d n lam W₀)
      (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (algebra F L d n lam hn hLang W₀))
      (SpecialLinearCentralizerSchemeR6.specialGroup F (Fin n) (fun _=>0))
      (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (algebra F L d n lam hn hLang W₀)) :=
  presentation F L d n lam hn hLang hDescent W₀
    (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam)
    (ScalarLabelOrbitWeightsR6.sourceWeights_sum L (scalarFrobenius F L) d n lam)

variable (z : Lˣ)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z hgraph

def graphPresentation :
    ClassicalSpecialLinearLeviPresentationR7.Presentation F L (Fin n)
      (standardWeights F L d n lam W₁)
      (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (algebra F L d n lam hn hLang W₁))
      (SpecialLinearCentralizerSchemeR6.specialGroup F (Fin n) (fun _=>0))
      (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (algebra F L d n lam hn hLang W₁)) :=
  presentation F L d n lam hn hLang hDescent W₁
    (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z hgraph)
    (ScalarLabelAllGraphWeightsR6.sourceWeights_sum L (scalarFrobenius F L) d n lam z hgraph)

end Feit.SourceLinearSpecialLeviPresentationR8
