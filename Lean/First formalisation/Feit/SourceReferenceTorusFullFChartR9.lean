import Feit.SourceLinearStandardBlockCoordinatesR8
import Feit.SourceUnitaryStandardBlockCoordinatesR8
import Feit.TypeAMonomialTorusBaseChangeR9

/-! The full original field/graph Frobenius preserves the reference diagonal
chart in the SAME original Lang frame over every commutative L-algebra.
The frame equation is derived from the original Lang equation and original
Frobenius index. All coefficient powers remain forward polynomial maps. -/
noncomputable section
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceReferenceTorusFullFChartR9
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalConcreteTorusBaseChangeR8

section Frame
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (f : ℕ) (hq : Nat.card F=p^f) (n : ℕ)
  (b : Bool) (v : Equiv.Perm (Fin n)) (C : GeneralLinearGroup (Fin n) L)
  (hC : permutationUnit L (1:Equiv.Perm (Fin n))*matrixAction L (qFrobeniusEquiv F L) b C=
    C*permutationUnit L v)
  (A : Type) [CommRing A] [Algebra L A]

include hq hC in
private theorem full_frame_of_equation :
    TypeATorusForwardConjugationR8.matrixWord L (Fin n) p f b 1 A
      (GeneralLinearGroup.map (algebraMap L A) C)=
      GeneralLinearGroup.map (algebraMap L A) C*permutationUnit A v := by
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p f A
      (algebraMap L A x)=algebraMap L A (qFrobeniusEquiv F L x) := by
    change (algebraMap L A x)^(p^f)=algebraMap L A (qFrobeniusEquiv F L x)
    rw [qFrobeniusEquiv_apply,hq,map_pow]
  have h := MatrixSemilinearBaseChangeR8.base_equation (Fin n) L
    (qFrobeniusEquiv F L) b 1 v C hC A
    (SpecialLinearPolynomialActionsR8.scalarPower L p f A) hf
  have h1 : permutationUnit A (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=A) (n:=Fin n)).toHomUnits)
  change permutationUnit A 1 * MatrixSemilinearBaseChangeR8.word (Fin n) A
    (SpecialLinearPolynomialActionsR8.scalarPower L p f A) b
      (GeneralLinearGroup.map (algebraMap L A) C) * (permutationUnit A 1)⁻¹=_
  simpa only [h1,one_mul,inv_one,mul_one] using h

include hq hC in
private theorem full_chart_of_equation (t : Fin n → Aˣ) :
    TypeATorusForwardConjugationR8.matrixWord L (Fin n) p f b 1 A
      (GeneralLinearGroup.map (algebraMap L A) C * diagonalUnit A (Fin n) t *
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) C *
        diagonalUnit A (Fin n) (fun i => t (v.symm i) ^
          (if b then -((p^f:ℕ):ℤ) else ((p^f:ℕ):ℤ))) *
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹ := by
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p f A
      (algebraMap L A x)=algebraMap L A (qFrobeniusEquiv F L x) := by
    change (algebraMap L A x)^(p^f)=algebraMap L A (qFrobeniusEquiv F L x)
    rw [qFrobeniusEquiv_apply,hq,map_pow]
  have h := MatrixSemilinearBaseChangeR8.conjugation_square (Fin n) L
    (qFrobeniusEquiv F L) b 1 v C hC A
    (SpecialLinearPolynomialActionsR8.scalarPower L p f A) hf
    (diagonalUnit A (Fin n) t)
  rw [TypeAMonomialTorusChartsR9.frobenius_diagonal] at h
  have ht : TypeAMonomialTorusChartsR9.diagonalAction (Fin n) A
      (SpecialLinearPolynomialActionsR8.scalarPower L p f A) b v t =
      (fun i => t (v.symm i) ^
        (if b then -((p^f:ℕ):ℤ) else ((p^f:ℕ):ℤ))) := by
    funext i
    exact TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower
      (L:=L) (b:=b) (A:=A) (p:=p) (k:=f) _
  rw [ht] at h
  exact h

end Frame

namespace Linear
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (f : ℕ) (hq : Nat.card F=p^f)
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "v" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam
variable (A : Type) [CommRing A] [Algebra L A]

include hq in
/-- The original full Frobenius has the SAME reference frame and source permutation. -/
theorem fullF_frame :
    TypeATorusForwardConjugationR8.matrixWord L (Fin n) p f false 1 A
      (GeneralLinearGroup.map (algebraMap L A) C0)=
      GeneralLinearGroup.map (algebraMap L A) C0*permutationUnit A v :=
  full_frame_of_equation F L p f hq n false v C0
    (SourceLinearStandardBlockCoordinatesR8.primal_equation F L d n lam hn hLang) A

include hq in
/-- All-algebra forward stability of the reference diagonal torus in SAME C0. -/
theorem fullF_chart (t : Fin n → Aˣ) :
    TypeATorusForwardConjugationR8.matrixWord L (Fin n) p f false 1 A
      (GeneralLinearGroup.map (algebraMap L A) C0 * diagonalUnit A (Fin n) t *
        (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) C0 *
        diagonalUnit A (Fin n) (fun i => t ((v).symm i) ^ (((p^f:ℕ):ℤ))) *
        (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹ := by
  simpa only [Bool.false_eq_true,if_false,if_true] using
    full_chart_of_equation F L p f hq n false v C0
      (SourceLinearStandardBlockCoordinatesR8.primal_equation F L d n lam hn hLang) A t

end Linear

namespace Unitary
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (f : ℕ) (hq : Nat.card F=p^f)
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "v" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
variable (A : Type) [CommRing A] [Algebra L A]

include hq in
/-- The original full Frobenius has the SAME reference frame and source permutation. -/
theorem fullF_frame :
    TypeATorusForwardConjugationR8.matrixWord L (Fin n) p f true 1 A
      (GeneralLinearGroup.map (algebraMap L A) C0)=
      GeneralLinearGroup.map (algebraMap L A) C0*permutationUnit A v :=
  full_frame_of_equation F L p f hq n true v C0
    (SourceUnitaryStandardBlockCoordinatesR8.primal_equation F L d n lam hn hLang) A

include hq in
/-- All-algebra forward stability of the reference diagonal torus in SAME C0. -/
theorem fullF_chart (t : Fin n → Aˣ) :
    TypeATorusForwardConjugationR8.matrixWord L (Fin n) p f true 1 A
      (GeneralLinearGroup.map (algebraMap L A) C0 * diagonalUnit A (Fin n) t *
        (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) C0 *
        diagonalUnit A (Fin n) (fun i => t ((v).symm i) ^ (-((p^f:ℕ):ℤ))) *
        (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹ := by
  simpa only [Bool.false_eq_true,if_false,if_true] using
    full_chart_of_equation F L p f hq n true v C0
      (SourceUnitaryStandardBlockCoordinatesR8.primal_equation F L d n lam hn hLang) A t

end Unitary

end Feit.SourceReferenceTorusFullFChartR9
