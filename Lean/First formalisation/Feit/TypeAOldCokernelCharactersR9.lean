import Feit.TypeALatticeCharacterLiftR9
import Feit.TypeALatticePrimalFixedCharactersR9
import Feit.TypeAOldPrimalTorusChartR9
import Feit.TypeAOldTorusLatticePointsR9

/-! Every complex character of the actual native difference cokernel is
evaluation at a point of the SAME original primal torus. The fixed tuple,
determinant condition, positive denominator and SAME psi lift are derived. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldCokernelCharactersR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeADiagonalFrobeniusR8 TypeADiagonalTorusRepresentationR8
open TypeAOldPrimalTorusHomR9 TypeALatticeCharacterLiftR9
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hq : Nat.card F=p^k)
local notation "I" => Fin D.n
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph
local notation "f" => TypeADiagonalPeriodR8.characterEnd I T.permutation q
local notation "Cok" => TypeALatticeProjectivePointsR8.Cokernel I T.permutation p k D.graph

include hq in
theorem diagonalFrobenius_power (u : DiagonalSL I Lˣ) :
    diagonalFrobenius F L D.n T.permutation D.graph u.val=
      (specialPointMap I T.permutation q Lˣ u).val := by
  funext i
  have he : diagonalFrobenius F L D.n T.permutation D.graph u.val i=
      ScalarLabelOptionalFieldR7.unitAction L D.graph
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (u.val (T.permutation.symm i)) := by
    cases D.graph <;> rfl
  rw [he,TypeAOldTorusLatticePointsR9.frobenius_eq F L p k hq,
    TypeAProjectiveTorusWordR8.unitAction_power]
  rfl

def diagonalTuple (chi : Multiplicative
    (TypeALatticeProjectivePointsR8.Cokernel (Fin D.n) T.permutation p k D.graph)→*ℂˣ) : DiagonalSL I Lˣ :=
  TypeALatticePrimalFixedCharactersR9.tuple I Lˣ
    (TypeALatticeCharacterLiftR9.latticeLift I T.permutation p k hk D.graph L psi chi)

include hq in
theorem diagonalTuple_fixed (chi : Multiplicative
    (TypeALatticeProjectivePointsR8.Cokernel (Fin D.n) T.permutation p k D.graph)→*ℂˣ) :
    diagonalFrobenius F L D.n T.permutation D.graph
      (diagonalTuple F L D lower T p k hk psi chi).val=
      (diagonalTuple F L D lower T p k hk psi chi).val := by
  rw [diagonalFrobenius_power F L D lower T p k hq]
  exact congrArg Subtype.val
    (TypeALatticePrimalFixedCharactersR9.tuple_fixed I Lˣ T.permutation q
      (TypeALatticeCharacterLiftR9.latticeLift I T.permutation p k hk D.graph L psi chi)
      (latticeLift_fixed I T.permutation p k hk D.graph L psi chi))

def primalPoint (chi : Multiplicative
    (TypeALatticeProjectivePointsR8.Cokernel (Fin D.n) T.permutation p k D.graph)→*ℂˣ) : torusPoints F L D lower T :=
  TypeAOldPrimalTorusChartR9.point F L D lower T
    (diagonalTuple F L D lower T p k hk psi chi)
    (diagonalTuple_fixed F L D lower T p k hk psi hq chi)

theorem primalPoint_value (chi : Multiplicative
    (TypeALatticeProjectivePointsR8.Cokernel (Fin D.n) T.permutation p k D.graph)→*ℂˣ) (x : Character I) :
    complexCharacter F L D lower T p psi x
      (primalPoint F L D lower T p k hk psi hq chi)=
      chi (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)) := by
  change (psi (Additive.toMul (evaluate I Lˣ
    (coordinatesHom F L D lower T (primalPoint F L D lower T p k hk psi hq chi)) x))).val=_
  rw [primalPoint,TypeAOldPrimalTorusChartR9.coordinates_point]
  change (psi (Additive.toMul (evaluate I Lˣ
    (TypeALatticePrimalFixedCharactersR9.tuple I Lˣ
      (TypeALatticeCharacterLiftR9.latticeLift I T.permutation p k hk D.graph L psi chi)) x))).val=_
  rw [TypeALatticePrimalFixedCharactersR9.tuple_evaluation]
  exact latticeLift_value I T.permutation p k hk D.graph L psi chi x

end Feit.TypeAOldCokernelCharactersR9
