import Feit.TypeAOrderedRadicalCentralizersR10
import Feit.TypeAOrderedReturnIdentificationR10

/-! WORK ONLY. The literal native ordered paired datum satisfies the two
full-point centralizer conditions using its constructed ReturnIdentification
and the SAME original full algebraic-centralizer hypothesis. Subgroup
congruence retains the entire dual tuple. No product centralizer hypothesis,
selected-series875 interpretation, or BDR cohomology law is introduced. -/
noncomputable section
namespace Feit.TypeANativeOrderedRadicalCentralizersR10
open Matrix ClassicalBlockRationalDLInterfaceR7
open TypeAOrderedReturnIdentificationR10 TypeAOrderedDualRadicalsR10
open TypeAOrderedRadicalCentralizersR10
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (hk : 0<k) (b : Bool)
  (v : Equiv.Perm (Fin D.n))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (H : Fin (r+1)→GeneralLinearGroup (Fin D.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
  (s : PairedCyclicProductToralDomainR9.rationalDual L p
    (ordered F L p D r k hk b v hv H hH).raw true)
  (hC : fullAlgebraicCentralizerContained F L D
    ((identification F L p D r k hk b v hv H hH hcard hzero).dualEquiv true s))

include hcard hzero hC in
theorem full_product_centralizer (g : Fin (r+1) → PGL L D.n)
    (hg : Commute g s.val) :
    g∈productLevi (Fin D.n) L (Fin (r+1)) D.weight := by
  let ss := (MulEquiv.subgroupCongr
    (dual_group_eq F L p D r k hk b v hv H hH true)) s
  have hcs : fullAlgebraicCentralizerContained F L D
      (TypeAOrderedFramedOldFixedR10.dualEquiv F L p D r k b v hcard hv true ss) := hC
  exact TypeAOrderedDualCentralizerR10.full_product_centralizer F L p D r k b v
    hcard hv ss hcs g hg

include hcard hzero hC in
theorem two_centralizer_inclusions :
    (∀g : Fin (r+1) → PGL L D.n,
      g∈productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight) →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight)).map
        (ordered F L p D r k hk b v hv H hH).raw.dual.toMonoidHom →
      Commute g s.val →
      g∈productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v)) ∧
    (∀g : Fin (r+1) → PGL L D.n,
      g∈productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v) →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v)).map
        (ordered F L p D r k hk b v hv H hH).raw.dual.toMonoidHom →
      Commute g s.val →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight)).map
        (ordered F L p D r k hk b v hv H hH).raw.dual.toMonoidHom) := by
  apply TypeAOrderedDualRadicalsR10.two_centralizer_inclusions
    (Fin D.n) L (Fin (r+1)) D.weight (varyingWeights F L D r b v) ?_ s.val ?_
    (ordered F L p D r k hk b v hv H hH).raw.dual
  · intro j i l
    exact SpecialLinearFixedFrameStrictFamilyR10.weight_fibers
      (Fin D.n) D.weight b v hv j.val i l
  · intro g hg
    exact full_product_centralizer F L p D r k hk b v hv H hH hcard hzero s hC g hg

end Feit.TypeANativeOrderedRadicalCentralizersR10
