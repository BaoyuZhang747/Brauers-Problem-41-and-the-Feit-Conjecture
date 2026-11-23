import Feit.TypeAOldTorusCyclicChartsR10
import Feit.TypeANormalizedPairedMatrixR10

/-! WORK ONLY. Every supplied old torus pair lifts to the exact normalized
ordered word. Its actual primal conjugators are H_j*C_j; dual conjugators
are inverse FIELD iterates of the supplied old dual conjugator. Both local
chart equations are derived on every coefficient algebra. The matrix-data
adapter is rfl for the concrete normalized WordDatum. No reverse torus
coverage, source applicability, character or series equality is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusPairedLiftR10
open Matrix ClassicalConcreteTorusBaseChangeR8 TypeATorusForwardConjugationR8
open PairedCyclicProductToralDomainR9 TypeANormalizedPairedMatrixR10

private theorem unitPower_zpow (L : Type) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (A : Type) [CommRing A] [Algebra L A] (k : ℕ) (b : Bool) (u : Aˣ) :
    unitPower L p A k b u=u^(if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)) :=
  TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower
    (L:=L) (b:=b) (A:=A) (p:=p) (k:=k) u

private theorem conjugateDiagonal_mul (L : Type) [Field L]
    (A : Type) [CommRing A] [Algebra L A] (m n : ℕ)
    (H C : Index m→GeneralLinearGroup (Fin n) L) (u : Index m→Fin n→Aˣ) :
    conjugateDiagonal L A (fun j=>H j*C j) u =
      fun j=>baseChange L A (H j)*conjugateDiagonal L A C u j*(baseChange L A (H j))⁻¹ := by
  funext j
  simp only [conjugateDiagonal,baseChange,map_mul]
  group

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (m k : ℕ) (hk : 0<k) (b : Bool) (v : Equiv.Perm (Fin D0.n))
  (hcard : Nat.card F=p^(k*(m+1)))
  (H : Index m→GeneralLinearGroup (Fin D0.n) L)
  (hv : ∀i j,D0.weight (v i)=D0.weight (v j) ↔ D0.weight i=D0.weight j)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L)
  (D : WordDatum L p m D0.n)
local notation "bb" => TypeAOldTorusCyclicChartsR10.graphFamily F L D0 m b
local notation "ee" => TypeAOldTorusCyclicChartsR10.rawPermutation F L D0 m v
variable (hD : D.toMatrixData=matrixData L p m D0.n D0.positive k hk
    (TypeAOldTorusCyclicChartsR10.graphFamily F L D0 m b)
    (TypeAOldTorusCyclicChartsR10.rawPermutation F L D0 m v) H D0.weight)
  (lower : Bool) (T : ClassicalBlockRationalDLInterfaceR7.TorusPair F L D0 lower)
local notation "CC" => TypeAOldTorusCyclicChartsR10.primalFrame F L p D0 m k b v lower T
local notation "DD" => TypeAOldTorusCyclicChartsR10.dualFrame F L p D0 m k b v lower T
local notation "tt" => TypeAOldTorusCyclicChartsR10.torusPermutation F L D0 m v lower T

include hcard hD in
private theorem primal_chart (A : Type) [CommRing A] [Algebra L A]
    (u : Index m→Fin D0.n→Aˣ) :
    primalPolynomial L p D.toMatrixData A (conjugateDiagonal L A (fun j=>H j*CC j) u)=
      conjugateDiagonal L A (fun j=>H j*CC j) (fun j i=>
        let h := (next m).symm j
        unitPower L p A (D.toMatrixData.step h) (D.toMatrixData.graph h) (u h ((tt h).symm i))) := by
  rw [hD]
  refine (primal_eq_framed L p m D0.n D0.positive k hk bb ee H D0.weight A
    (conjugateDiagonal L A (fun j=>H j*CC j) u)).trans ?_
  refine (congrArg (TypeAFramePolynomialConjugationR9.polynomial
    (Index m) (Fin D0.n) L p (fun _=>k)
    (fun j=>bb ((next m).symm j)) (fun j=>ee ((next m).symm j))
    (next m).symm H A) (conjugateDiagonal_mul L A m D0.n H CC u)).trans ?_
  refine (TypeAFramePolynomialConjugationR9.conjugation_square
    (Index m) (Fin D0.n) L p (fun _=>k)
    (fun j=>bb ((next m).symm j)) (fun j=>ee ((next m).symm j))
    (next m).symm H A (conjugateDiagonal L A CC u)).trans ?_
  funext j
  have hnext : CycleFactorReversalR9.next m ((next m).symm j)=j :=
    (next m).apply_symm_apply j
  have hc := TypeAOldTorusCyclicChartsR10.primal_arrow F L p D0 m k b v hcard lower T A
    ((next m).symm j) (u ((next m).symm j))
  rw [hnext] at hc
  change baseChange L A (H j)*matrixWord L (Fin D0.n) p k
    (bb ((next m).symm j)) (ee ((next m).symm j)) A
    (conjugateDiagonal L A CC u ((next m).symm j))*(baseChange L A (H j))⁻¹=_
  change baseChange L A (H j)*matrixWord L (Fin D0.n) p k
    (bb ((next m).symm j)) (ee ((next m).symm j)) A
    (GeneralLinearGroup.map (algebraMap L A) (CC ((next m).symm j))*
      diagonalUnit A (Fin D0.n) (u ((next m).symm j))*
      (GeneralLinearGroup.map (algebraMap L A) (CC ((next m).symm j)))⁻¹)*
    (baseChange L A (H j))⁻¹=_
  rw [hc]
  simp only [conjugateDiagonal,baseChange,matrixData,map_mul,unitPower_zpow]
  group

include hcard hD in
private theorem dual_chart (A : Type) [CommRing A] [Algebra L A]
    (u : Index m→Fin D0.n→Aˣ) :
    dualPolynomial L p D.toMatrixData A (conjugateDiagonal L A DD u)=
      conjugateDiagonal L A DD (fun j i=>unitPower L p A
        (D.toMatrixData.step j) (D.toMatrixData.graph j) (u (next m j) (tt j i))) := by
  rw [hD,dual_eq_bare]
  funext j
  have hc := TypeAOldTorusCyclicChartsR10.dual_arrow F L p D0 m k b v hcard lower T A j (u (next m j))
  have hnext : CycleFactorReversalR9.next m j = (PairedCyclicProductToralDomainR9.next m) j := rfl
  rw [hnext] at hc
  simpa only [BareCyclicGLPolynomialPeriodR9.bare,conjugateDiagonal,baseChange,
    matrixData,unitPower_zpow] using hc

/-- The SAME supplied old pair, with no extra torus or return premise. -/
def torusPair : TorusPair L p D lower where
  primalConjugator := fun j=>H j*CC j
  dualConjugator := DD
  permutation := tt
  primal_equation := by
    intro A _ _ u
    exact primal_chart (F:=F) (L:=L) (p:=p) (D0:=D0) (m:=m) (k:=k) (hk:=hk)
      (b:=b) (v:=v) (hcard:=hcard) (H:=H) (D:=D) (hD:=hD) (lower:=lower) (T:=T) A u
  dual_equation := by
    intro A _ _ u
    exact dual_chart (F:=F) (L:=L) (p:=p) (D0:=D0) (m:=m) (k:=k) (hk:=hk)
      (b:=b) (v:=v) (hcard:=hcard) (H:=H) (D:=D) (hD:=hD) (lower:=lower) (T:=T) A u
  lower_primal := by
    intro hl j
    change H j*CC j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D.toMatrixData.weight L
    rw [hD]
    exact (GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L).mul_mem
      (hH j) (TypeAOldTorusCyclicChartsR10.primalFrame_lower F L p D0 m k b v lower T hv hl j)
  lower_dual := by
    intro hl j
    change DD j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D.toMatrixData.weight L
    rw [hD]
    exact TypeAOldTorusCyclicChartsR10.dualFrame_lower F L p D0 m k b v lower T hv hl j

/-- At coordinate zero the original primal conjugator is literal when H(0)=1. -/
theorem primal_zero (hH0 : H 0=1) :
    (torusPair F L p D0 m k hk b v hcard H hv hH D hD lower T).primalConjugator 0=
      T.primalConjugator := by
  change H 0*CC 0=T.primalConjugator
  rw [hH0,one_mul]
  rfl

/-- The dual zero conjugator is always the supplied old dual conjugator. -/
theorem dual_zero :
    (torusPair F L p D0 m k hk b v hcard H hv hH D hD lower T).dualConjugator 0=
      T.dualConjugator := rfl

end Feit.TypeAOldTorusPairedLiftR10
