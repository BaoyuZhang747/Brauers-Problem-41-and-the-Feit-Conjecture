import Feit.SourceUnitaryAlgebraDescentR7
import Feit.ConjugateWeightDescentPointsR7

/-! The SAME original quadratic algebra has the same literal matrix range
as its descended conjugate block algebra over EVERY commutative L-algebra.
The K-action is the composition of the original e with the L-algebra map.
This specializes the already proved tower comparison, without new input. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.SourceUnitaryAlgebraBaseChangeR7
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

variable (A : Type*) [CommRing A] [Algebra L A]

include hDescent in
theorem range_eq (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    letI : Algebra K A := Algebra.compHom A e.toRingHom
    LinearMap.range (MatrixSubalgebraBaseChangeR7.baseChange K A (Fin n)
      (algebra F L d n lam hn hLang K e w)).toLinearMap =
    LinearMap.range (MatrixSubalgebraBaseChangeR7.baseChange L A (Fin n)
      (conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (solution F L d n lam hn hLang))).toLinearMap := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : Algebra K A := Algebra.compHom A e.toRingHom
  letI : IsScalarTower K L A := .of_algebraMap_eq' rfl
  exact ConjugateWeightDescentPointsR7.range_eq K L (Fin n)
    (standardWeights F L d n lam w) (solution F L d n lam hn hLang)
    ((SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)^2)
    (SourceUnitaryQuadraticFrobeniusR7.square_fibers F L d n lam w hw)
    (SourceUnitaryQuadraticFrobeniusR7.solution_coefficients F L K hquad e d n lam hn hLang)
    hDescent A

include hDescent in
theorem unit_points_eq (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    letI : Algebra K A := Algebra.compHom A e.toRingHom
    MatrixSubalgebraUnitFunctorR7.points K A (Fin n)
      (algebra F L d n lam hn hLang K e w) =
    MatrixSubalgebraUnitFunctorR7.points L A (Fin n)
      (conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (solution F L d n lam hn hLang)) := by
  letI : Algebra K A := Algebra.compHom A e.toRingHom
  ext g
  simp only [MatrixSubalgebraUnitFunctorR7.mem_points_iff_range,
    range_eq F L d n lam hn hLang K hquad e hDescent A w hw]

end Feit.SourceUnitaryAlgebraBaseChangeR7
