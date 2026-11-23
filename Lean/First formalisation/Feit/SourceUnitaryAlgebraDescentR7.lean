import Feit.SourceUnitaryQuadraticFrobeniusR7
import Feit.SourceUnitaryRationalAlgebraR7
import Feit.ConjugateWeightAlgebraDescentR7
import Feit.MatrixSubalgebraBaseChangeR7

/-! Effective K-descent of the original unitary source algebra, with its
SAME original quadratic embedding and chosen Lang solution. Squaring the
inverse-q equation supplies the required K-Frobenius stability. The old
universal descent instance is explicitly over K and the SAME L. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.SourceUnitaryAlgebraDescentR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceUnitaryRationalAlgebraR7 SourceUnitaryLangDescentR6
open ConjugateWeightMatrixAlgebraR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (hn : 0<n) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam

def descendedEquiv (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    letI : Algebra K L := e.toRingHom.toAlgebra
    L ⊗[K] algebra F L d n lam hn hLang K e w ≃ₐ[L]
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (solution F L d n lam hn hLang) := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact ConjugateWeightAlgebraDescentR7.descendedEquiv K L (Fin n)
    (standardWeights F L d n lam w) (solution F L d n lam hn hLang)
    ((SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)^2)
    (SourceUnitaryQuadraticFrobeniusR7.square_fibers F L d n lam w hw)
    (SourceUnitaryQuadraticFrobeniusR7.solution_coefficients F L K hquad e d n lam hn hLang)
    hDescent

theorem descendedEquiv_val (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (x : letI : Algebra K L := e.toRingHom.toAlgebra
      L ⊗[K] algebra F L d n lam hn hLang K e w) :
    letI : Algebra K L := e.toRingHom.toAlgebra
    (descendedEquiv F L d n lam hn hLang K hquad e hDescent w hw x).val =
      MatrixSubalgebraBaseChangeR7.baseChange K L (Fin n)
        (algebra F L d n lam hn hLang K e w) x := rfl

theorem descendedEquiv_tmul (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (a : L) (b : algebra F L d n lam hn hLang K e w) :
    letI : Algebra K L := e.toRingHom.toAlgebra
    (descendedEquiv F L d n lam hn hLang K hquad e hDescent w hw (a ⊗ₜ[K] b)).val =
      a • b.val.map e := rfl

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam

def orbitEquiv :
    letI : Algebra K L := e.toRingHom.toAlgebra
    L ⊗[K] algebra F L d n lam hn hLang K e W₀ ≃ₐ[L]
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam W₀)
        (solution F L d n lam hn hLang) := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact descendedEquiv F L d n lam hn hLang K hquad e hDescent W₀
    (SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam)

theorem orbitEquiv_tmul (a : L) (b : algebra F L d n lam hn hLang K e W₀) :
    letI : Algebra K L := e.toRingHom.toAlgebra
    (orbitEquiv F L d n lam hn hLang K hquad e hDescent (a ⊗ₜ[K] b)).val =
      a • b.val.map e := rfl

variable (z : Lˣ)
  (hgraph : ∀ x,weight L (inverseFrobenius F L) d n lam (z*x⁻¹)=
    weight L (inverseFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z hgraph

def graphEquiv :
    letI : Algebra K L := e.toRingHom.toAlgebra
    L ⊗[K] algebra F L d n lam hn hLang K e W₁ ≃ₐ[L]
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam W₁)
        (solution F L d n lam hn hLang) := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact descendedEquiv F L d n lam hn hLang K hquad e hDescent W₁
    (SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z hgraph)

theorem graphEquiv_tmul (a : L) (b : algebra F L d n lam hn hLang K e W₁) :
    letI : Algebra K L := e.toRingHom.toAlgebra
    (graphEquiv F L d n lam hn hLang K hquad e hDescent z hgraph (a ⊗ₜ[K] b)).val =
      a • b.val.map e := rfl

end Feit.SourceUnitaryAlgebraDescentR7
