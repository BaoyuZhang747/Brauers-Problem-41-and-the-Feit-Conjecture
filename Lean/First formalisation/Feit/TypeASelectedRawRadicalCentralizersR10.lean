import Feit.TypeANativeOrderedRadicalCentralizersR10
import Feit.TypeAPairedWordExtR10

/-! WORK ONLY. The exact raw matrix-data equality exported by the selected
source identifies its raw word. The supplied actual ReturnIdentification is
retained: its coordinate-zero equation gives only the needed equality of
old parameter points. No equality of paired records or references is used. -/
noncomputable section
namespace Feit.TypeASelectedRawRadicalCentralizersR10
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
  (W : PairedCyclicProductToralDomainR9.WordDatum L p r D.n)
  (hmatrix : W.toMatrixData=(ordered F L p D r k hk b v hv H hH).raw.toMatrixData)
  (R : PairedCyclicProductToralDomainR9.ReturnIdentification L p F r D W)
  (s : PairedCyclicProductToralDomainR9.rationalDual L p W true)
  (hC : fullAlgebraicCentralizerContained F L D (R.dualEquiv true s))

include hcard hzero hmatrix hC in
theorem full_product_centralizer (g : Fin (r+1) → PGL L D.n)
    (hg : Commute g s.val) :
    g∈productLevi (Fin D.n) L (Fin (r+1)) D.weight := by
  have hraw := TypeAPairedWordExtR10.ext_matrix L p hmatrix
  subst W
  have he : R.dualEquiv true s=
      (identification F L p D r k hk b v hv H hH hcard hzero).dualEquiv true s := by
    apply Subtype.ext
    exact (R.dual_coordinate true s).trans
      ((identification F L p D r k hk b v hv H hH hcard hzero).dual_coordinate true s).symm
  rw [he] at hC
  exact TypeANativeOrderedRadicalCentralizersR10.full_product_centralizer
    F L p D r k hk b v hv H hH hcard hzero s hC g hg

include hcard hzero hmatrix hC in
theorem two_centralizer_inclusions :
    (∀g : Fin (r+1) → PGL L D.n,
      g∈productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight) →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight)).map W.dual.toMonoidHom →
      Commute g s.val →
      g∈productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v)) ∧
    (∀g : Fin (r+1) → PGL L D.n,
      g∈productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v) →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (varyingWeights F L D r b v)).map W.dual.toMonoidHom →
      Commute g s.val →
      g∈(productStrict (Fin D.n) L (Fin (r+1)) (fun _=>D.weight)).map W.dual.toMonoidHom) := by
  apply TypeAOrderedDualRadicalsR10.two_centralizer_inclusions
    (Fin D.n) L (Fin (r+1)) D.weight (varyingWeights F L D r b v) ?_ s.val ?_ W.dual
  · intro j i l
    exact SpecialLinearFixedFrameStrictFamilyR10.weight_fibers
      (Fin D.n) D.weight b v hv j.val i l
  · intro g hg
    exact full_product_centralizer F L p D r k hk b v hv H hH hcard hzero W hmatrix R s hC g hg

end Feit.TypeASelectedRawRadicalCentralizersR10
