import Feit.TypeAOrderedToralTransportR10
import Feit.TypeANativeToralRelationsR10
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! The exact product evaluation of the transported SAME-U character.
The supplied numerator array is telescoped along the actual permutations,
including the distinct closing sign. The original h, xi and psi are kept;
the old relation has one common constant. This uses the existing old
toral-duality evaluation input and makes no new product-source assertion. -/
noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedToralEvaluationR10
open Matrix PairedCyclicProductToralDomainR9
open ProjectiveDiagonalCentralizerR6 SignedPrimeTorusDenominatorR8
open TypeAVaryingTorusReturnR10 TypeAVaryingTorusTupleR10
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀i j,D0.weight (v i)=D0.weight (v j)↔D0.weight i=D0.weight j)
  (H : Index r→GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P
local notation "oldPair" => TypeAOrderedTorusZeroR10.torusPair
  F L p D0 r k hk sgn v hv H hH
local notation "eP" => TypeAOrderedTorusZeroEquivR10.primalEquiv
  F L p D0 r k hk sgn v hv H hH hcard hzero
local notation "eD" => TypeAOrderedTorusZeroEquivR10.dualEquiv
  F L p D0 r k hk sgn v hv H hH hcard hzero

theorem dualCharacter_apply
    (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi U)
    (lower : Bool) (T : TorusPair L p W lower)
    (h : ℕ) (xi : Lˣ) (a b : Index r→Fin D0.n→ℤ) (c : Index r→ℤ)
    (u : Index r→Fin D0.n→Lˣ)
    (s : dualTorusPoints L p W lower T) (t : torusPoints L p W lower T)
    (hh : 0<h) (hcop : h.Coprime p)
    (hxi : (psi xi).val=SignedComplexRootsR4.root (h:ℤ))
    (hrel : ∀j i,signedPrimePower p (MatrixData.step (WordDatum.toMatrixData W) j) (MatrixData.graph (WordDatum.toMatrixData W) j)*
      a (next r j) (T.permutation j i)-a j i=(h:ℤ)*b j i+c j)
    (hs : ∀j,s.val.val j=ProjGenLinGroup.mk
      (T.dualConjugator j*diagonalUnit L (Fin D0.n) (fun i=>xi^a j i)*(T.dualConjugator j)⁻¹))
    (ht : ∀j,t.val.val j=T.primalConjugator j*diagonalUnit L (Fin D0.n) (u j)*
      (T.primalConjugator j)⁻¹)
    (hdet : ∀j,∏i,u j i=1) :
    TypeAOrderedToralTransportR10.dualCharacter F L p D0 r k hk sgn v hv H hH
      hcard hzero psi U lower T s t=(psi (∏j,∏i,u j i^b j i)).val := by
  let B : Fin D0.n→ℤ := fun i=>∑j : Index r,(signedPrimePower p k sgn)^j.val*
    b j (permutationPrefix (extend r T.permutation) j.val i)
  let C : ℤ := ∑j : Index r,(signedPrimePower p k sgn)^j.val*c j
  let T0 := oldPair lower T hcard hzero
  let s0 := eD lower T s
  let t0 := eP lower T t
  have hsign : signedPrimePower p (k*(r+1)) D0.graph=
      ClassicalToralDualityEvaluationInterfaceR7.signedCard F D0.graph := by
    simp only [signedPrimePower,ClassicalToralDualityEvaluationInterfaceR7.signedCard,
      hcard,Nat.cast_pow]
  have hreturn (i : Fin D0.n) :
      ClassicalToralDualityEvaluationInterfaceR7.signedCard F D0.graph*
        a 0 (T0.permutation i)-a 0 i=(h:ℤ)*B i+C := by
    have he := TypeANativeToralRelationsR10.return_relation L p W lower T k sgn D0.graph
      (fun _=>rfl) (fun _=>rfl) (h:ℤ) a b c hrel i
    rw [hsign] at he
    exact he
  have hs0 : s0.val.val=ProjGenLinGroup.mk
      (T0.dualConjugator*diagonalUnit L (Fin D0.n) (fun i=>xi^a 0 i)*T0.dualConjugator⁻¹) := by
    rw [TypeAOrderedTorusZeroEquivR10.dualEquiv_zero]
    exact hs 0
  have ht0 : t0.val.val=T0.primalConjugator*diagonalUnit L (Fin D0.n) (u 0)*
      T0.primalConjugator⁻¹ := by
    rw [TypeAOrderedTorusZeroEquivR10.primalEquiv_zero]
    exact ht 0
  have hold := hEval D0 lower T0 h xi (a 0) B C (u 0) s0 t0
    hh hcop hxi hreturn hs0 ht0 (hdet 0)
  have hprod := TypeANativeToralRelationsR10.evaluation_product L p W lower T k sgn D0.graph
    (fun _=>rfl) (fun _=>rfl) t u ht b
  change U.dualCharacter D0 lower T0 s0 t0=_
  rw [hold,hprod]

end Feit.TypeAOrderedToralEvaluationR10
