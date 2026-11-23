import Feit.TypeAOldTorusReturnLiftR10
import Feit.TypeAOrderedTorusZeroR10

/-! WORK ONLY. Projection to coordinate zero recovers the SAME supplied
old TorusPair after its concrete ordered lift. Internal torus labels stay
v and the closing label is T.permutation * (v^r)^-1. Their ordered product
is proved without any commutation assumption. No reverse equality of an
arbitrary native torus record or source-series assertion is made here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusRoundtripR10
open TypeAVaryingTorusReturnR10 TypeAVaryingTorusTupleR10

private theorem prefix_internal {I : Type} (r : ℕ) (v t : Equiv.Perm I) (q : ℕ) :
    q≤r → permutationPrefix
      (extend r (Fin.lastCases (t*(v^r)⁻¹) (fun _=>v))) q=v^q := by
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hq
    have hqr : q<r := Nat.lt_of_succ_le hq
    have he : extend r (Fin.lastCases (t*(v^r)⁻¹) (fun _=>v)) q=v := by
      change extend r (Fin.lastCases (t*(v^r)⁻¹) (fun _=>v))
        (Fin.castSucc (⟨q,hqr⟩ : Fin r)).val=v
      rw [extend_val]
      change Fin.lastCases (t*(v^r)⁻¹) (fun _=>v)
        (Fin.castSucc (⟨q,hqr⟩ : Fin r))=v
      simp only [Fin.lastCases_castSucc]
    rw [permutationPrefix,he,ih (Nat.le_of_succ_le hq),pow_succ']

theorem permutationPrefix_closing {I : Type} (r : ℕ) (v t : Equiv.Perm I) :
    permutationPrefix (extend r (Fin.lastCases (t*(v^r)⁻¹) (fun _=>v))) (r+1)=t := by
  have he : extend r (Fin.lastCases (t*(v^r)⁻¹) (fun _=>v)) r=t*(v^r)⁻¹ := by
    change extend r (Fin.lastCases (t*(v^r)⁻¹) (fun _=>v)) (Fin.last r).val=_
    rw [extend_val]
    simp
  rw [permutationPrefix,he,prefix_internal r v t r le_rfl]
  group

open Matrix ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (hk : 0<k) (b : Bool)
  (v : Equiv.Perm (Fin D.n))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (H : Fin (r+1)→MatrixGL L D.n)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)

private theorem pair_ext (lower : Bool) (S T : TorusPair F L D lower)
    (hp : S.primalConjugator=T.primalConjugator)
    (hd : S.dualConjugator=T.dualConjugator) (he : S.permutation=T.permutation) : S=T := by
  cases S
  cases T
  cases hp
  cases hd
  cases he
  rfl

theorem monodromy_liftedPair (lower : Bool) (T : TorusPair F L D lower) :
    TypeAOrderedTorusZeroR10.monodromy F L p D r k hk b v hv H hH lower
      (TypeAOldTorusReturnLiftR10.liftedPair F L p D r k hk b v hv H hH hcard lower T)=
      T.permutation := by
  change permutationPrefix
    (extend r (Fin.lastCases (T.permutation*(v^r)⁻¹) (fun _=>v))) (r+1)=T.permutation
  exact permutationPrefix_closing r v T.permutation

/-- Literal old-pair recovery, including both conjugators and the permutation. -/
theorem zeroPair_liftedPair (lower : Bool) (T : TorusPair F L D lower) :
    TypeAOrderedTorusZeroR10.torusPair F L p D r k hk b v hv H hH lower
      (TypeAOldTorusReturnLiftR10.liftedPair F L p D r k hk b v hv H hH hcard lower T)
      hcard hzero=T := by
  apply pair_ext F L D lower
  · exact TypeAOldTorusPairedLiftR10.primal_zero F L p D r k hk b v hcard H hv hH
      (TypeAOrderedReturnIdentificationR10.ordered F L p D r k hk b v hv H hH).raw
      (by rfl) lower T hzero
  · exact TypeAOldTorusPairedLiftR10.dual_zero F L p D r k hk b v hcard H hv hH
      (TypeAOrderedReturnIdentificationR10.ordered F L p D r k hk b v hv H hH).raw
      (by rfl) lower T
  · exact monodromy_liftedPair F L p D r k hk b v hv H hH hcard lower T

end Feit.TypeAOldTorusRoundtripR10
