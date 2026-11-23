import Feit.SourceLinearStandardBlockCoordinatesR8
import Feit.SourceUnitaryStandardBlockCoordinatesR8
import Feit.MatrixPrimeFrobeniusR6

/-! The original full field/graph Frobenius equation in the SAME Lang frame,
expressed as the base-field matrix automorphism needed by the wrap theorem.
Only the existing original primal equation and q=p^f are used. -/
noncomputable section
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceReferenceTorusFullFActionR9
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3

private theorem full_frame_of_equation
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (f : ℕ) (hq : Nat.card F=p^f) (n : ℕ)
    (b : Bool) (v : Equiv.Perm (Fin n)) (C : GeneralLinearGroup (Fin n) L)
    (hC : permutationUnit L (1:Equiv.Perm (Fin n))*matrixAction L (qFrobeniusEquiv F L) b C=
      C*permutationUnit L v) :
    matrixAction L (iterateFrobeniusEquiv L p f) b C=C*permutationUnit L v := by
  have he : qFrobeniusEquiv F L=iterateFrobeniusEquiv L p f := by
    ext x
    change qFrobeniusEquiv F L x=x^(p^f)
    rw [qFrobeniusEquiv_apply,hq]
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  simpa only [hp,one_mul,he] using hC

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

include hq in
/-- Exact base-field full-F action in the original reference frame. -/
theorem fullF_frame :
    matrixAction L (iterateFrobeniusEquiv L p f) false C0=C0*permutationUnit L v :=
  full_frame_of_equation F L p f hq n false v C0
    (SourceLinearStandardBlockCoordinatesR8.primal_equation F L d n lam hn hLang)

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

include hq in
/-- Exact base-field full-F action in the original reference frame. -/
theorem fullF_frame :
    matrixAction L (iterateFrobeniusEquiv L p f) true C0=C0*permutationUnit L v :=
  full_frame_of_equation F L p f hq n true v C0
    (SourceUnitaryStandardBlockCoordinatesR8.primal_equation F L d n lam hn hLang)

end Unitary

end Feit.SourceReferenceTorusFullFActionR9
