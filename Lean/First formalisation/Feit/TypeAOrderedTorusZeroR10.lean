import Feit.TypeANativeTorusChartReturnR10
import Feit.TypeAOrderedNativeMatrixReturnR10
import Feit.TypeAOldPrimeWordR10
import Feit.TypeAOrderedPairedConstructorR10

/-! Every actual torus of the ordered native word determines an original
TorusPair at coordinate zero. Its permutation is the literal local product,
its conjugators are unchanged, and both old GL equations are derived from
all-algebra native equations plus the full matrix returns. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedTorusZeroR10
open Matrix PairedCyclicProductToralDomainR9
open TypeAOrderedFrameReturnR10 TypeANormalizedPairedMatrixR10
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (H : Index r→GeneralLinearGroup (Fin D.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
  (lower : Bool)
  (T : TorusPair L p (TypeAOrderedPairedConstructorR10.datum r D.n D.weight
    v D.permutation hv D.fibers F L p D.positive k hk b D.graph H hH).raw lower)

local notation "W" => PairedCyclicProductToralDomainR9.PairedWordDatum.raw (TypeAOrderedPairedConstructorR10.datum r D.n D.weight
  v D.permutation hv D.fibers F L p D.positive k hk b D.graph H hH)

def monodromy : Equiv.Perm (Fin D.n) :=
  TypeAVaryingTorusReturnR10.permutationPrefix
    (TypeAVaryingTorusTupleR10.extend r T.permutation) (r+1)

theorem base_self (C : GeneralLinearGroup (Fin D.n) L) : baseChange L L C=C := by
  apply Units.ext
  ext i j
  rfl

theorem primal_equation (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
    (u : Fin D.n→Lˣ) :
    ClassicalBlockRationalDLInterfaceR7.matrixFrobenius F L D.n D.permutation D.graph
      (T.primalConjugator 0*ClassicalConcreteTorusBaseChangeR8.diagonalUnit L (Fin D.n) u*
        (T.primalConjugator 0)⁻¹)=
    T.primalConjugator 0*ClassicalConcreteTorusBaseChangeR8.diagonalUnit L (Fin D.n)
      (ClassicalBlockRationalDLInterfaceR7.diagonalFrobenius F L D.n
        (monodromy F L p D r k hk b v hv H hH lower T) D.graph u)*
      (T.primalConjugator 0)⁻¹ := by
  have hc := TypeANativeTorusChartReturnR10.primal_zero_return L p W lower T k b D.graph
    (fun _=>rfl) (fun _=>rfl) L (fun _=>u)
  have hm : WordDatum.toMatrixData W=matrixData L p r D.n D.positive k hk
      (arrowGraph r b D.graph) (arrowPermutation r v D.permutation) H D.weight := rfl
  rw [hm,TypeAOrderedNativeMatrixReturnR10.primal_return L p r D.n D.positive k hk
    b D.graph v D.permutation H D.weight L hzero] at hc
  simpa only [conjugateDiagonal,base_self,monodromy,
    TypeAOldPrimeWordR10.matrixWord_eq F L p (k*(r+1)) D.n hcard,
    TypeAOldPrimeWordR10.diagonalFrobenius_eq F L p (k*(r+1)) D.n hcard] using hc

theorem dual_equation (hcard : Nat.card F=p^(k*(r+1))) (u : Fin D.n→Lˣ) :
    ClassicalBlockRationalDLInterfaceR7.matrixFrobenius F L D.n D.permutation.symm D.graph
      (T.dualConjugator 0*ClassicalConcreteTorusBaseChangeR8.diagonalUnit L (Fin D.n) u*
        (T.dualConjugator 0)⁻¹)=
    T.dualConjugator 0*ClassicalConcreteTorusBaseChangeR8.diagonalUnit L (Fin D.n)
      (ClassicalBlockRationalDLInterfaceR7.diagonalFrobenius F L D.n
        (monodromy F L p D r k hk b v hv H hH lower T).symm D.graph u)*
      (T.dualConjugator 0)⁻¹ := by
  have hc := TypeANativeTorusChartReturnR10.dual_zero_return L p W lower T k b D.graph
    (fun _=>rfl) (fun _=>rfl) L (fun _=>u)
  have hm : WordDatum.toMatrixData W=matrixData L p r D.n D.positive k hk
      (arrowGraph r b D.graph) (arrowPermutation r v D.permutation) H D.weight := rfl
  rw [hm,TypeAOrderedNativeMatrixReturnR10.dual_return L p r D.n D.positive k hk
    b D.graph v D.permutation H D.weight L] at hc
  simpa only [conjugateDiagonal,base_self,monodromy,
    TypeAOldPrimeWordR10.matrixWord_eq F L p (k*(r+1)) D.n hcard,
    TypeAOldPrimeWordR10.diagonalFrobenius_eq F L p (k*(r+1)) D.n hcard] using hc

def torusPair (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1) :
    ClassicalBlockRationalDLInterfaceR7.TorusPair F L D lower where
  primalConjugator := T.primalConjugator 0
  dualConjugator := T.dualConjugator 0
  permutation := monodromy F L p D r k hk b v hv H hH lower T
  primal_equation := primal_equation F L p D r k hk b v hv H hH lower T hcard hzero
  dual_equation := dual_equation F L p D r k hk b v hv H hH lower T hcard
  lower_primal h := T.lower_primal h 0
  lower_dual h := T.lower_dual h 0

end Feit.TypeAOrderedTorusZeroR10
