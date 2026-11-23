import Feit.TypeAOldTorusChartsR9
import Feit.TypeALatticeSourceInjectivityR9
import Feit.TypeALatticeProjectiveRepresentativesR9

/-! The constructed native lattice points land in the actual old-domain
dual torus, using its SAME chosen chart. Actual field cardinality fixes the
prime-power word. The construction is injective; no surjectivity is claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusLatticePointsR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeADiagonalTorusRepresentationR8 TypeALatticeProjectivePointsR8
open TypeAOldTorusChartsR9 FiniteFieldFixedMatricesR3 LangFixedTransporterR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p)

def baseIndex : Fin D.n := ⟨0,D.positive⟩

abbrev Cokernel := TypeALatticeProjectivePointsR8.Cokernel (Fin D.n) T.permutation p k D.graph

def diagonalPoint (x : Cokernel F L D lower T p k) : ProjectiveDiagonal (Fin D.n) Lˣ :=
  torusPoint (Fin D.n) T.permutation p k hk D.graph L psi (baseIndex F L D) x

variable (hq : Nat.card F=p^k)
include hq

theorem frobenius_eq : qFrobeniusEquiv F L=iterateFrobeniusEquiv L p k := by
  apply RingEquiv.ext
  intro x
  rw [qFrobeniusEquiv_apply,hq]
  rfl

theorem diagonalPoint_fixed (x : Cokernel F L D lower T p k) :
    diagonalAction F L D lower T (diagonalPoint F L D lower T p k hk psi x)=
      diagonalPoint F L D lower T p k hk psi x := by
  change TypeAProjectiveDiagonalEmbeddingR8.quotientAction (Fin D.n) L T.permutation.symm
    (ScalarLabelOptionalFieldR7.unitAction L D.graph (qFrobeniusEquiv F L))
      (diagonalPoint F L D lower T p k hk psi x)=_
  rw [frobenius_eq F L p k hq,
    ←TypeALatticeProjectiveFixedR8.torusWord_eq_action
      (Fin D.n) T.permutation p k D.graph L (baseIndex F L D)]
  exact torusPoint_fixed (Fin D.n) T.permutation p k hk D.graph L psi (baseIndex F L D) x

def diagonalFixedHom : Multiplicative (Cokernel F L D lower T p k)→*
    fixedSubgroup (diagonalAction F L D lower T) where
  toFun x := ⟨diagonalPoint F L D lower T p k hk psi x.toAdd,
    diagonalPoint_fixed F L D lower T p k hk psi hq x.toAdd⟩
  map_one' := Subtype.ext (torusPoint_zero (Fin D.n) T.permutation p k hk D.graph L psi (baseIndex F L D))
  map_mul' x y := Subtype.ext (torusPoint_add (Fin D.n) T.permutation p k hk D.graph L psi
    (baseIndex F L D) x.toAdd y.toAdd)

def pointHom : Multiplicative (Cokernel F L D lower T p k)→*dualTorusPoints F L D lower T :=
  (fixedPoint F L D lower T).comp (diagonalFixedHom F L D lower T p k hk psi hq)

@[simp] theorem pointHom_value (x : Multiplicative (Cokernel F L D lower T p k)) :
    (pointHom F L D lower T p k hk psi hq x).val.val=
      chart F L D lower T (diagonalPoint F L D lower T p k hk psi x.toAdd) := rfl

theorem pointHom_injective : Function.Injective (pointHom F L D lower T p k hk psi hq) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply TypeALatticeSourceInjectivityR9.torusPoint_injective
    (Fin D.n) T.permutation p k hk D.graph L psi (baseIndex F L D)
  apply chart_injective F L D lower T
  exact congrArg (fun s : dualTorusPoints F L D lower T=>s.val.val) h

end Feit.TypeAOldTorusLatticePointsR9
