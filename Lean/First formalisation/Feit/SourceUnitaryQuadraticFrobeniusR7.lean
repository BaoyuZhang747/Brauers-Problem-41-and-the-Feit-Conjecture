import Feit.SourceStandardFrobeniusIndexR7
import Feit.StandardUnitaryMatrixActionsR7
import Feit.QuadraticScalarFrobeniusR6
import Feit.SourceUnitaryCentralizerLangR7

/-! Squaring the SAME original unitary Lang equation gives the literal
quadratic-field coefficient equation. The quadratic embedding supplies the
K-algebra structure on the SAME L; no solution over K is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryQuadraticFrobeniusR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteFieldFixedMatricesR3 StandardUnitaryFixedPointsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 SourceUnitaryLangDescentR6
open SourceStandardFrobeniusIndexR7.Unitary

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def coefficientFrobenius : L ≃+* L := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact qFrobeniusEquiv K L

theorem coefficientFrobenius_apply (x : L) :
    coefficientFrobenius F L K hquad e x=x^Nat.card K := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact qFrobeniusEquiv_apply K L x

theorem standardF_square (n : ℕ) (g : GeneralLinearGroup (Fin n) L) :
    standardF F L n (standardF F L n g)=coefficients (coefficientFrobenius F L K hquad e) g := by
  simp only [standardF_apply]
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F L (qFrobeniusEquiv F L (g.val i j))=
    coefficientFrobenius F L K hquad e (g.val i j)
  rw [FiniteUnitaryFixedMatricesR3.qFrobenius_square F K L hquad,
    coefficientFrobenius_apply]

variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

theorem solution_coefficients [IsAlgClosed L] (hn : 0<n)
    (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L) :
    coefficients (coefficientFrobenius F L K hquad e) (solution F L d n lam hn hLang)=
      solution F L d n lam hn hLang * permutationUnit L ((standardIndex F L d n lam)^2) := by
  rw [← standardF_square F L K hquad e,
    solution_standardF F L d n lam hn hLang, map_mul,
    solution_standardF F L d n lam hn hLang,
    StandardUnitaryMatrixActionsR7.standardF_permutation, mul_assoc]
  congr 1
  apply Units.ext
  change (Matrix.permMatrixHom (R:=L) (n:=Fin n)) (standardIndex F L d n lam) *
    (Matrix.permMatrixHom (R:=L) (n:=Fin n)) (standardIndex F L d n lam) =
      (Matrix.permMatrixHom (R:=L) (n:=Fin n)) ((standardIndex F L d n lam)^2)
  rw [map_pow,pow_two]

theorem square_fibers
    (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j, w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
    (i j : Fin n) :
    (w ∘ (indexEquiv F L d n lam).symm) (((standardIndex F L d n lam)^2) i)=
      (w ∘ (indexEquiv F L d n lam).symm) (((standardIndex F L d n lam)^2) j) ↔
    (w ∘ (indexEquiv F L d n lam).symm) i=(w ∘ (indexEquiv F L d n lam).symm) j :=
  WeightFiberCycleR6.power_preserves (Fin n) (w ∘ (indexEquiv F L d n lam).symm)
    (standardIndex F L d n lam)
    (standardWeights_fibers F L d n lam w hw) 2 i j

end Feit.SourceUnitaryQuadraticFrobeniusR7
