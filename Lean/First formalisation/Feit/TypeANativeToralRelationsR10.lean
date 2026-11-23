import Feit.TypeANativeTorusCoordinatesR10
import Feit.TypeATorusEvaluationProductR10
import Feit.TypeATorusExponentReturnR10

/-! The actual ordered native chart discharges the local coordinate
recurrences. The supplied exponent relation telescopes with the distinct
closing sign, and the same finite product evaluates at coordinate zero. -/
noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeToralRelationsR10
open Matrix PairedCyclicProductToralDomainR9 TypeAOrderedFrameReturnR10
open SignedPrimeTorusDenominatorR8 TypeAVaryingTorusReturnR10 TypeAVaryingTorusTupleR10
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) (T : TorusPair L p D lower)
  (k : ℕ) (sgn epsilon : Bool)
  (hstep : ∀j,D.step j=k) (hgraph : ∀j,D.graph j=arrowGraph r sgn epsilon j)

include hstep hgraph in
theorem primal_internal (t : torusPoints L p D lower T) (u : Index r→Fin n→Lˣ)
    (hu : ∀j,t.val.val j=T.primalConjugator j*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) (u j)*
      (T.primalConjugator j)⁻¹) (j : Fin r) (i : Fin n) :
    u j.succ (T.permutation j.castSucc i)=u j.castSucc i^(signedPrimePower p k sgn) := by
  have he := TypeANativeTorusCoordinatesR10.primal_coordinates_step L p D lower T t u hu j.castSucc i
  have hn : next r j.castSucc=j.succ := CycleFactorReversalR9.next_castSucc r j
  rw [hn,hstep,hgraph] at he
  simpa only [arrowGraph,Fin.lastCases_castSucc] using he

include hstep hgraph in
theorem evaluation_product (t : torusPoints L p D lower T) (u : Index r→Fin n→Lˣ)
    (hu : ∀j,t.val.val j=T.primalConjugator j*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) (u j)*
      (T.primalConjugator j)⁻¹) (b : Index r→Fin n→ℤ) :
    (∏j,∏i,u j i^b j i)=
      ∏i,u 0 i^(∑j : Index r,(signedPrimePower p k sgn)^j.val*
        b j (permutationPrefix (extend r T.permutation) j.val i)) :=
  TypeATorusEvaluationProductR10.evaluation_product r T.permutation
    (signedPrimePower p k sgn) u
    (primal_internal L p D lower T k sgn epsilon hstep hgraph t u hu) b

include hstep hgraph in
theorem return_relation (h : ℤ) (a b : Index r→Fin n→ℤ) (c : Index r→ℤ)
    (hrel : ∀j i,signedPrimePower p (D.step j) (D.graph j)*
      a (next r j) (T.permutation j i)-a j i=h*b j i+c j) (i : Fin n) :
    signedPrimePower p (k*(r+1)) epsilon*
      a 0 (permutationPrefix (extend r T.permutation) (r+1) i)-a 0 i =
      h*(∑j : Index r,(signedPrimePower p k sgn)^j.val*
        b j (permutationPrefix (extend r T.permutation) j.val i))+
      ∑j : Index r,(signedPrimePower p k sgn)^j.val*c j := by
  have hs (j : Fin r) (i : Fin n) :
      signedPrimePower p k sgn*a j.succ (T.permutation j.castSucc i)-a j.castSucc i=
        h*b j.castSucc i+c j.castSucc := by
    have he := hrel j.castSucc i
    have hn : next r j.castSucc=j.succ := CycleFactorReversalR9.next_castSucc r j
    rw [hn,hstep,hgraph] at he
    simpa only [arrowGraph,Fin.lastCases_castSucc] using he
  have ht (i : Fin n) :
      signedPrimePower p k (TypeAPrimeGraphWrapChartsR9.wrapGraph (r+1) sgn epsilon)*
        a 0 (T.permutation (Fin.last r) i)-a (Fin.last r) i=h*b (Fin.last r) i+c (Fin.last r) := by
    have he := hrel (Fin.last r) i
    have hn : next r (Fin.last r)=0 := CycleFactorReversalR9.next_last r
    rw [hn,hstep,hgraph] at he
    simpa only [arrowGraph,Fin.lastCases_last] using he
  have he := TypeATorusExponentReturnR10.return_relation r T.permutation
    (signedPrimePower p k sgn)
    (signedPrimePower p k (TypeAPrimeGraphWrapChartsR9.wrapGraph (r+1) sgn epsilon))
    h a b c hs ht i
  rw [mul_comm ((signedPrimePower p k sgn)^r),TypeAReferenceTorusReturnR9.signed_wrap] at he
  exact he

end Feit.TypeANativeToralRelationsR10
