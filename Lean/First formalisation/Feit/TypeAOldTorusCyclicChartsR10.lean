import Feit.TypeAOldTorusClosingChartsR10
import Feit.CycleFactorReversalR9

/-! WORK ONLY. A supplied old torus pair gives literal ordered cyclic
conjugators and all-algebra local chart equations. Pure field iterates keep
the conjugators in the SAME Levi. Internal labels remain v, and the closing
label is Tv*(v^m)^-1. No converse or geometric-torus coverage is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldTorusCyclicChartsR10
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalConcreteTorusBaseChangeR8
open TypeATorusForwardConjugationR8 TypeAPrimeGraphWrapChartsR9
open WeightCentralizerFrobeniusPowerR6 CycleFactorReversalR9
open TypeAOldTorusFramesR10

section Internal
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b : Bool)
  (v : Equiv.Perm I) (C : GeneralLinearGroup I L)
  (A : Type) [CommRing A] [Algebra L A]

private theorem diagonalAction_power (e : Equiv.Perm I) (u : I→Aˣ) :
    TypeAMonomialTorusChartsR9.diagonalAction I A
      (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b e u =
      fun i=>u (e.symm i)^(if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)) := by
  funext i
  exact TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower
    (L:=L) (b:=b) (A:=A) (p:=p) (k:=k) _

private theorem forward_polynomial (j : ℕ) (u : I→Aˣ) :
    matrixWord L I p k b v A
      (GeneralLinearGroup.map (algebraMap L A) (forward I L v b (iterateFrobeniusEquiv L p k) C j)*
        diagonalUnit A I u*
        (GeneralLinearGroup.map (algebraMap L A) (forward I L v b (iterateFrobeniusEquiv L p k) C j))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (forward I L v b (iterateFrobeniusEquiv L p k) C (j+1))*
        diagonalUnit A I (fun i=>u (v.symm i)^(if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) (forward I L v b (iterateFrobeniusEquiv L p k) C (j+1)))⁻¹ := by
  have ha (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A (algebraMap L A x)=
      algebraMap L A (iterateFrobeniusEquiv L p k x) :=
    (map_pow (algebraMap L A) x (p^k)).symm
  have hh := forward_chart I L v b (iterateFrobeniusEquiv L p k) C A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) ha j u
  rw [diagonalAction_power] at hh
  exact hh

private theorem backward_polynomial (j : ℕ) (u : I→Aˣ) :
    matrixWord L I p k b v.symm A
      (GeneralLinearGroup.map (algebraMap L A) (backward I L v b (iterateFrobeniusEquiv L p k) C (j+1))*
        diagonalUnit A I u*
        (GeneralLinearGroup.map (algebraMap L A) (backward I L v b (iterateFrobeniusEquiv L p k) C (j+1)))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (backward I L v b (iterateFrobeniusEquiv L p k) C j)*
        diagonalUnit A I (fun i=>u (v i)^(if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) (backward I L v b (iterateFrobeniusEquiv L p k) C j))⁻¹ := by
  have ha (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A (algebraMap L A x)=
      algebraMap L A (iterateFrobeniusEquiv L p k x) :=
    (map_pow (algebraMap L A) x (p^k)).symm
  have hh := backward_chart I L v b (iterateFrobeniusEquiv L p k) C A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) ha j u
  rw [diagonalAction_power] at hh
  exact hh

private theorem forward_eq_power (j : ℕ) :
    forward I L v b (iterateFrobeniusEquiv L p k) C j=
      ((ambient I L v b (iterateFrobeniusEquiv L p k))^j) C :=
  (TypeACyclicFixedEquivR10.power_apply _ _ j C).symm

private theorem backward_eq_power (j : ℕ) :
    backward I L v b (iterateFrobeniusEquiv L p k) C j=
      ((ambient I L v.symm b (iterateFrobeniusEquiv L p k))^j).symm C := by
  unfold backward
  rw [←TypeACyclicFixedEquivR10.power_apply]
  change (((ambient I L v.symm b (iterateFrobeniusEquiv L p k))⁻¹)^j) C=
    ((ambient I L v.symm b (iterateFrobeniusEquiv L p k))^j)⁻¹ C
  rw [inv_pow]
end Internal

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (m k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (hcard : Nat.card F=p^(k*(m+1))) (lower : Bool) (T : TorusPair F L D lower)

def graphFamily : Fin (m+1)→Bool :=
  Fin.lastCases (wrapGraph (m+1) b D.graph) (fun _=>b)

def rawPermutation : Fin (m+1)→Equiv.Perm (Fin D.n) :=
  Fin.lastCases (D.permutation*(v^m)⁻¹) (fun _=>v)

def torusPermutation : Fin (m+1)→Equiv.Perm (Fin D.n) :=
  Fin.lastCases (T.permutation*(v^m)⁻¹) (fun _=>v)

def primalFrame (i : Fin (m+1)) : GeneralLinearGroup (Fin D.n) L :=
  forward (Fin D.n) L v b (iterateFrobeniusEquiv L p k) T.primalConjugator i.val

def dualFrame (i : Fin (m+1)) : GeneralLinearGroup (Fin D.n) L :=
  backward (Fin D.n) L v b (iterateFrobeniusEquiv L p k) T.dualConjugator i.val

@[simp] theorem primalFrame_zero : primalFrame F L p D m k b v lower T 0=T.primalConjugator := rfl
@[simp] theorem dualFrame_zero : dualFrame F L p D m k b v lower T 0=T.dualConjugator := rfl

variable (hv : ∀i j,D.weight (v i)=D.weight (v j) ↔ D.weight i=D.weight j)

include hv in
theorem primalFrame_lower (h : lower=true) (i : Fin (m+1)) :
    primalFrame F L p D m k b v lower T i∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L :=
  forward_mem (Fin D.n) L v b (iterateFrobeniusEquiv L p k) T.primalConjugator
    D.weight hv (T.lower_primal h) i.val

include hv in
theorem dualFrame_lower (h : lower=true) (i : Fin (m+1)) :
    dualFrame F L p D m k b v lower T i∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L :=
  backward_mem (Fin D.n) L v b (iterateFrobeniusEquiv L p k) T.dualConjugator
    D.weight hv (T.lower_dual h) i.val

variable (A : Type) [CommRing A] [Algebra L A]

include hcard in
theorem primal_arrow (i : Fin (m+1)) (u : Fin D.n→Aˣ) :
    matrixWord L (Fin D.n) p k (graphFamily F L D m b i) (rawPermutation F L D m v i) A
      (GeneralLinearGroup.map (algebraMap L A) (primalFrame F L p D m k b v lower T i)*
        diagonalUnit A (Fin D.n) u*
        (GeneralLinearGroup.map (algebraMap L A) (primalFrame F L p D m k b v lower T i))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (primalFrame F L p D m k b v lower T (next m i))*
        diagonalUnit A (Fin D.n) (fun a=>u ((torusPermutation F L D m v lower T i).symm a)^
          (if graphFamily F L D m b i then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) (primalFrame F L p D m k b v lower T (next m i)))⁻¹ := by
  cases i using Fin.lastCases with
  | last =>
    simpa [graphFamily,rawPermutation,torusPermutation,primalFrame,forward_eq_power] using
      TypeAOldTorusClosingChartsR10.primal_chart F L p D m k b v hcard lower T A u
  | cast i =>
    simpa [graphFamily,rawPermutation,torusPermutation,primalFrame] using
      forward_polynomial (Fin D.n) L p k b v T.primalConjugator A i.val u

include hcard in
theorem dual_arrow (i : Fin (m+1)) (u : Fin D.n→Aˣ) :
    matrixWord L (Fin D.n) p k (graphFamily F L D m b i) (rawPermutation F L D m v i).symm A
      (GeneralLinearGroup.map (algebraMap L A) (dualFrame F L p D m k b v lower T (next m i))*
        diagonalUnit A (Fin D.n) u*
        (GeneralLinearGroup.map (algebraMap L A) (dualFrame F L p D m k b v lower T (next m i)))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (dualFrame F L p D m k b v lower T i)*
        diagonalUnit A (Fin D.n) (fun a=>u (torusPermutation F L D m v lower T i a)^
          (if graphFamily F L D m b i then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) (dualFrame F L p D m k b v lower T i))⁻¹ := by
  cases i using Fin.lastCases with
  | last =>
    simpa [graphFamily,rawPermutation,torusPermutation,dualFrame,backward_eq_power] using
      TypeAOldTorusClosingChartsR10.dual_chart F L p D m k b v hcard lower T A u
  | cast i =>
    simpa [graphFamily,rawPermutation,torusPermutation,dualFrame] using
      backward_polynomial (Fin D.n) L p k b v T.dualConjugator A i.val u

end Feit.TypeAOldTorusCyclicChartsR10
