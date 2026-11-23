import Feit.ConjugateWeightAlgebraDescentR7
import Feit.SourceStandardFrobeniusIndexR7
import Feit.SourceLinearCentralizerLangR7
import Feit.MatrixSubalgebraBaseChangeR7

/-! Effective algebra descent for the ORIGINAL linear source, with its SAME
chosen Lang matrix and index equivalence. The all-orbit and compensated-graph
all-pair endpoints derive Frobenius fibre preservation, rather than asking
for it as a new hypothesis. Only the registered old universal inputs remain. -/

noncomputable section
open scoped Classical TensorProduct
namespace Feit.SourceLinearAlgebraDescentR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceLinearRationalAlgebraR7 SourceLinearLangChoiceR6
open FiniteClassicalLangStatementR6 ConjugateWeightMatrixAlgebraR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L (Fin n))
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam

def descendedEquiv (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    L ⊗[F] algebra F L d n lam hn hLang w ≃ₐ[L]
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (conjugator F L d n lam hn hLang) :=
  ConjugateWeightAlgebraDescentR7.descendedEquiv F L (Fin n)
    (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang)
    hDescent

theorem descendedEquiv_val (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (x : L ⊗[F] algebra F L d n lam hn hLang w) :
    (descendedEquiv F L d n lam hn hLang hDescent w hw x).val =
      MatrixSubalgebraBaseChangeR7.baseChange F L (Fin n)
        (algebra F L d n lam hn hLang w) x := rfl

theorem descendedEquiv_tmul (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (a : L) (b : algebra F L d n lam hn hLang w) :
    (descendedEquiv F L d n lam hn hLang hDescent w hw (a ⊗ₜ[F] b)).val =
      a • b.val.map (algebraMap F L) := rfl

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

def orbitEquiv :
    L ⊗[F] algebra F L d n lam hn hLang W₀ ≃ₐ[L]
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam W₀)
        (conjugator F L d n lam hn hLang) :=
  descendedEquiv F L d n lam hn hLang hDescent W₀
    (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam)

theorem orbitEquiv_val (x : L ⊗[F] algebra F L d n lam hn hLang W₀) :
    (orbitEquiv F L d n lam hn hLang hDescent x).val =
      MatrixSubalgebraBaseChangeR7.baseChange F L (Fin n)
        (algebra F L d n lam hn hLang W₀) x := rfl

variable (z : Lˣ)
  (hgraph : ∀ x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=
    weight L (scalarFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z hgraph

def graphEquiv :
    L ⊗[F] algebra F L d n lam hn hLang W₁ ≃ₐ[L]
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam W₁)
        (conjugator F L d n lam hn hLang) :=
  descendedEquiv F L d n lam hn hLang hDescent W₁
    (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z hgraph)

theorem graphEquiv_val (x : L ⊗[F] algebra F L d n lam hn hLang W₁) :
    (graphEquiv F L d n lam hn hLang hDescent z hgraph x).val =
      MatrixSubalgebraBaseChangeR7.baseChange F L (Fin n)
        (algebra F L d n lam hn hLang W₁) x := rfl

end Feit.SourceLinearAlgebraDescentR7
