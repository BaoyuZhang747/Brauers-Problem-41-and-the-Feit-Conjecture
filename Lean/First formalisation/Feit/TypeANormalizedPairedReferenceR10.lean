import Feit.TypeANormalizedPairedMatrixR10
import Feit.TypeAFramedReferenceTorusR9

/-! WORK ONLY, pending native868 own gates and the exact parent passes.
The reference tori are the literal frame-conjugated diagonal torus and the
opposite diagonal torus. The equality hD is a local matrix-data adapter,
discharged by rfl for the actual normalized WordDatum constructor. It is
not a torus-existence, duality, or published-source premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANormalizedPairedReferenceR10
open Matrix PairedCyclicProductToralDomainR9 TypeANormalizedPairedMatrixR10
open ClassicalConcreteTorusBaseChangeR8

variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (r n : ℕ) (hn : 0<n) (k : ℕ) (hk : 0<k)
  (b : Index r → Bool) (e : Index r → Equiv.Perm (Fin n))
  (H : Index r → GeneralLinearGroup (Fin n) L) (w : Fin n → ℤ)
  (D : WordDatum L p r n)
  (hD : D.toMatrixData=matrixData L p r n hn k hk b e H w)
  (hH : ∀j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L)

def reference : TorusPair L p D true where
  primalConjugator := H
  dualConjugator := fun _=>1
  permutation := e
  primal_equation := by
    intro A _ _ u
    change primalPolynomial L p D.toMatrixData A (conjugateDiagonal L A H u)=
      conjugateDiagonal L A H (fun j i=>
        let h := (next r).symm j
        unitPower L p A (D.toMatrixData.step h) (D.toMatrixData.graph h)
          (u h ((e h).symm i)))
    rw [hD,primal_eq_framed]
    exact
      TypeAFramedReferenceTorusR9.framed_diagonal
        (Index r) (Fin n) L p (fun _=>k)
        (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j))
        (next r).symm H A u
  dual_equation := by
    intro A _ _ u
    change dualPolynomial L p D.toMatrixData A (conjugateDiagonal L A (fun _=>1) u)=
      conjugateDiagonal L A (fun _=>1) (fun j i=>
        unitPower L p A (D.toMatrixData.step j) (D.toMatrixData.graph j)
          (u (next r j) (e j i)))
    rw [hD,dual_eq_bare]
    have hone (u : Index r → Fin n → Aˣ) :
        conjugateDiagonal L A (fun _=>1) u=(fun j=>diagonalUnit A (Fin n) (u j)) := by
      funext j
      change GeneralLinearGroup.map (algebraMap L A) (1 : GeneralLinearGroup (Fin n) L)*
        diagonalUnit A (Fin n) (u j)*
        (GeneralLinearGroup.map (algebraMap L A) (1 : GeneralLinearGroup (Fin n) L))⁻¹=_
      simp only [map_one,one_mul,inv_one,mul_one]
    simp_rw [hone]
    exact
      TypeAFramedReferenceTorusR9.product_diagonal
        (Index r) (Fin n) L p (fun _=>k) b (fun j=>(e j).symm) (next r) A u
  lower_primal := by
    intro _ j
    change H j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) D.toMatrixData.weight L
    rw [hD]
    exact hH j
  lower_dual := by
    intro _ j
    exact (GeneralLinearWeightCentralizerR6.centralizer (Fin n) D.weight L).one_mem

/-- The root-subset condition is the SAME original equal-weight relation. -/
def paired (he : ∀j i h, w (e j i)=w (e j h) ↔ w i=w h) :
    PairedWordDatum L p r n where
  raw := D
  reference := reference L p r n hn k hk b e H w D hD hH
  reference_block_iff := by
    intro j i h
    change D.toMatrixData.weight (e j i)=D.toMatrixData.weight (e j h) ↔
      D.toMatrixData.weight i=D.toMatrixData.weight h
    rw [hD]
    exact he j i h

end Feit.TypeANormalizedPairedReferenceR10
