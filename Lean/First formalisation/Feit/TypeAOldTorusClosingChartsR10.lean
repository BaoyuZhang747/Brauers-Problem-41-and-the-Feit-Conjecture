import Feit.TypeAOldTorusClosingResidualR10
import Feit.TypeAMonomialTorusBaseChangeR9

/-! WORK ONLY. The actual old-pair closing residuals give the two forward
polynomial chart squares on every coefficient algebra. The two arrows share
the closing label Tv*v^(-m), with the required inverse orientation on the
dual side. Inverse field powers appear only in constant conjugator matrices. -/
noncomputable section
namespace Feit.TypeAOldTorusClosingChartsR10
open Matrix MatrixPermutationConjugationR3 ClassicalConcreteTorusBaseChangeR8
open WeightCentralizerFrobeniusPowerR6 ClassicalBlockRationalDLInterfaceR7
open TypeAPrimeGraphWrapChartsR9 TypeATorusForwardConjugationR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (m k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (hcard : Nat.card F=p^(k*(m+1))) (lower : Bool) (T : TorusPair F L D lower)
  (A : Type) [CommRing A] [Algebra L A]

include hcard in
theorem primal_chart (t : Fin D.n→Aˣ) :
    matrixWord L (Fin D.n) p k (wrapGraph (m+1) b D.graph) (D.permutation*(v^m)⁻¹) A
      (GeneralLinearGroup.map (algebraMap L A)
          (((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m) T.primalConjugator)*
        diagonalUnit A (Fin D.n) t*
        (GeneralLinearGroup.map (algebraMap L A)
          (((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m) T.primalConjugator))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) T.primalConjugator*
        diagonalUnit A (Fin D.n) (fun i=>t ((T.permutation*(v^m)⁻¹).symm i)^
          (if wrapGraph (m+1) b D.graph then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator)⁻¹ := by
  obtain ⟨d,hd⟩ := TypeAOldTorusClosingResidualR10.primal_closing_residual
    F L p D m k b v hcard lower T
  have hp : T.primalConjugator⁻¹*1*
      matrixWord L (Fin D.n) p k (wrapGraph (m+1) b D.graph) (D.permutation*(v^m)⁻¹) L
        (((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m) T.primalConjugator)=
      diagonalUnit L (Fin D.n) d*permutationUnit L (T.permutation*D.permutation⁻¹) := by
    rw [mul_one,←TypeACorrectedWordPointsR9.ambient_polynomial]
    exact hd
  have h := TypeAMonomialTorusBaseChangeR9.polynomial_chart
    (I:=Fin D.n) (L:=L) (b:=wrapGraph (m+1) b D.graph)
    (e:=D.permutation*(v^m)⁻¹) (w:=T.permutation*D.permutation⁻¹)
    (Y:=1) (Csource:=((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m)
      T.primalConjugator) (Ctarget:=T.primalConjugator) (d:=d) (A:=A) (p:=p) (k:=k) hp t
  simp only [map_one,one_mul,inv_one,mul_one] at h
  rw [TypeAOldTorusFramesR10.primal_wrap_permutation] at h
  exact h

include hcard in
theorem dual_chart (t : Fin D.n→Aˣ) :
    matrixWord L (Fin D.n) p k (wrapGraph (m+1) b D.graph) (D.permutation*(v^m)⁻¹).symm A
      (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator*diagonalUnit A (Fin D.n) t*
        (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A)
          (((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m).symm
            T.dualConjugator)*
        diagonalUnit A (Fin D.n) (fun i=>t ((T.permutation*(v^m)⁻¹) i)^
          (if wrapGraph (m+1) b D.graph then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A)
          (((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m).symm
            T.dualConjugator))⁻¹ := by
  obtain ⟨d,hd⟩ := TypeAOldTorusClosingResidualR10.dual_closing_residual
    F L p D m k b v hcard lower T
  have hp :
      (((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m).symm
        T.dualConjugator)⁻¹*1*
      matrixWord L (Fin D.n) p k (wrapGraph (m+1) b D.graph) (D.permutation*(v^m)⁻¹).symm L
        T.dualConjugator=
      diagonalUnit L (Fin D.n) d*
        permutationUnit L ((v^m)*(T.permutation⁻¹*D.permutation)*(v^m)⁻¹) := by
    rw [mul_one,←TypeACorrectedWordPointsR9.ambient_polynomial]
    exact hd
  have h := TypeAMonomialTorusBaseChangeR9.polynomial_chart
    (I:=Fin D.n) (L:=L) (b:=wrapGraph (m+1) b D.graph)
    (e:=(D.permutation*(v^m)⁻¹).symm)
    (w:=(v^m)*(T.permutation⁻¹*D.permutation)*(v^m)⁻¹)
    (Y:=1) (Csource:=T.dualConjugator)
    (Ctarget:=((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m).symm
      T.dualConjugator) (d:=d) (A:=A) (p:=p) (k:=k) hp t
  simp only [map_one,one_mul,inv_one,mul_one] at h
  have he : ((v^m)*(T.permutation⁻¹*D.permutation)*(v^m)⁻¹)*
      (D.permutation*(v^m)⁻¹).symm=(T.permutation*(v^m)⁻¹).symm :=
    TypeAOldTorusFramesR10.dual_wrap_permutation (I:=Fin D.n) (e:=v)
      D.permutation T.permutation m
  rw [he] at h
  simpa only [Equiv.symm_symm] using h

end Feit.TypeAOldTorusClosingChartsR10
