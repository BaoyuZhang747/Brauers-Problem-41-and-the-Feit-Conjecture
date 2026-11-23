import Feit.TypeAOrderedDualCentralizerR10
import Feit.SpecialLinearFixedFrameStrictFamilyR10

/-! WORK ONLY. The actual opposite dual word and the actual ordered radical
weights satisfy the two full-point centralizer inclusions from the SAME old
full algebraic-centralizer hypothesis. No product-centralizer containment
is assumed. These are field-point inclusions; reduced algebraic subgroup
recognition, selected-series875 and the BDR cohomology theorem are separate. -/
noncomputable section
namespace Feit.TypeAOrderedRadicalCentralizersR10
open Matrix ClassicalBlockRationalDLInterfaceR7
open TypeAOrderedFramedOldFixedR10 TypeAOrderedDualRadicalsR10
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))

/-- The actual forward ordered weights, in the SAME original index set. -/
def varyingWeights : Fin (r+1) → Fin D.n → ℤ :=
  fun j=>SpecialLinearSkewStrictFamilyR8.weight (Fin D.n) D.weight b v j.val

theorem two_centralizer_inclusions (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j) ↔ D.weight i=D.weight j)
    (s : dualGroup F L p D r k b v true)
    (hC : fullAlgebraicCentralizerContained F L D
      (dualEquiv F L p D r k b v hcard hv true s)) :
    (∀g : Fin (r+1) → PGL L D.n,
      g∈productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight) →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight)).map
        (dualAut F L p D r k b v).toMonoidHom →
      Commute g s.val →
      g∈productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v)) ∧
    (∀g : Fin (r+1) → PGL L D.n,
      g∈productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v) →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v)).map
        (dualAut F L p D r k b v).toMonoidHom →
      Commute g s.val →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight)).map
        (dualAut F L p D r k b v).toMonoidHom) := by
  apply TypeAOrderedDualRadicalsR10.two_centralizer_inclusions
    (Fin D.n) L (Fin (r+1)) D.weight (varyingWeights F L D r b v) ?_ s.val ?_
    (dualAut F L p D r k b v)
  · intro j i l
    exact SpecialLinearFixedFrameStrictFamilyR10.weight_fibers
      (Fin D.n) D.weight b v hv j.val i l
  · intro g hg
    exact TypeAOrderedDualCentralizerR10.full_product_centralizer F L p D r k b v
      hcard hv s hC g hg

end Feit.TypeAOrderedRadicalCentralizersR10
