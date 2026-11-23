import Feit.TypeAOldTorusResidualR10
import Feit.TypeAMonomialTorusBaseChangeR9

/-! WORK ONLY. The arbitrary old torus equation extends to every coefficient
algebra through its proved monomial residual, retaining the diagonal factor.
The public polynomial charts derive coefficient compatibility from q=p^f.
No inverse Frobenius on a test algebra, literal residual-one frame equation,
or all-torus/source applicability premise is introduced. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldTorusAllAlgebraR10
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalConcreteTorusBaseChangeR8
open TypeAMonomialTorusChartsR9 FiniteFieldFixedMatricesR3

section Residual
variable (L : Type) [Field L] (n : ℕ) (E v : Equiv.Perm (Fin n))
  (b : Bool) (sigma : L≃+*L) (C : GeneralLinearGroup (Fin n) L)
  (d : Fin n→Lˣ)
  (hres : C⁻¹*permutationUnit L E*matrixAction L sigma b C=
    diagonalUnit L (Fin n) d*permutationUnit L v)
  (A : Type) [CommRing A] [Algebra L A] (a : A→+*A)
  (ha : ∀x, a (algebraMap L A x)=algebraMap L A (sigma x))

include hres ha in
private theorem chart_of_residual (t : Fin n→Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius (Fin n) A a b E
      (GeneralLinearGroup.map (algebraMap L A) C*diagonalUnit A (Fin n) t*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) C*
        diagonalUnit A (Fin n) (diagonalAction (Fin n) A a b v t)*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹ := by
  have h1L : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  have h1A : permutationUnit A (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=A) (n:=Fin n)).toHomUnits)
  have hr : C⁻¹*permutationUnit L E*
      MatrixSemilinearBaseChangeR8.frobenius (Fin n) L sigma.toRingHom b 1 C=
        diagonalUnit L (Fin n) d*permutationUnit L v := by
    change C⁻¹*permutationUnit L E*(permutationUnit L 1*
      MatrixSemilinearBaseChangeR8.word (Fin n) L sigma.toRingHom b C*
        (permutationUnit L 1)⁻¹)=_
    rw [h1L,one_mul,inv_one,mul_one,MatrixSemilinearBaseChangeR8.word_field]
    exact hres
  have h := TypeAMonomialTorusBaseChangeR9.base_chart (Fin n) L sigma.toRingHom
    b 1 v (permutationUnit L E) C C d hr A a ha t
  simp only [MatrixSemilinearBaseChangeR8.permutation_map] at h
  change permutationUnit A E*(permutationUnit A 1*
      MatrixSemilinearBaseChangeR8.word (Fin n) A a b
        (GeneralLinearGroup.map (algebraMap L A) C*diagonalUnit A (Fin n) t*
          (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)*
        (permutationUnit A 1)⁻¹)*(permutationUnit A E)⁻¹=
    GeneralLinearGroup.map (algebraMap L A) C*
      diagonalUnit A (Fin n) (diagonalAction (Fin n) A a b (v*1) t)*
      (GeneralLinearGroup.map (algebraMap L A) C)⁻¹ at h
  change permutationUnit A E*MatrixSemilinearBaseChangeR8.word (Fin n) A a b
    (GeneralLinearGroup.map (algebraMap L A) C*diagonalUnit A (Fin n) t*
      (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)*(permutationUnit A E)⁻¹=_
  simpa only [h1A,one_mul,inv_one,mul_one] using h

end Residual

section OldPair
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (A : Type) [CommRing A] [Algebra L A]
  (a : A→+*A) (ha : ∀x, a (algebraMap L A x)=algebraMap L A (qFrobeniusEquiv F L x))

include ha in
theorem primal_chart (t : Fin D.n→Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius (Fin D.n) A a D.graph D.permutation
      (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator*diagonalUnit A (Fin D.n) t*
        (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) T.primalConjugator*
        diagonalUnit A (Fin D.n) (diagonalAction (Fin D.n) A a D.graph T.permutation t)*
        (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator)⁻¹ := by
  obtain ⟨d,hd⟩ := TypeAOldTorusResidualR10.primal_residual
    (F:=F) (L:=L) (D:=D) (lower:=lower) (T:=T)
  exact chart_of_residual L D.n D.permutation T.permutation D.graph
    (qFrobeniusEquiv F L) T.primalConjugator d hd A a ha t

include ha in
theorem dual_chart (t : Fin D.n→Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius (Fin D.n) A a D.graph D.permutation.symm
      (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator*diagonalUnit A (Fin D.n) t*
        (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) T.dualConjugator*
        diagonalUnit A (Fin D.n) (diagonalAction (Fin D.n) A a D.graph T.permutation.symm t)*
        (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator)⁻¹ := by
  obtain ⟨d,hd⟩ := TypeAOldTorusResidualR10.dual_residual
    (F:=F) (L:=L) (D:=D) (lower:=lower) (T:=T)
  exact chart_of_residual L D.n D.permutation.symm T.permutation.symm D.graph
    (qFrobeniusEquiv F L) T.dualConjugator d hd A a ha t

variable (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)

include hq in
theorem primal_polynomial_chart (t : Fin D.n→Aˣ) :
    TypeATorusForwardConjugationR8.matrixWord L (Fin D.n) p f D.graph D.permutation A
      (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator*diagonalUnit A (Fin D.n) t*
        (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) T.primalConjugator*
        diagonalUnit A (Fin D.n) (fun i=>t (T.permutation.symm i)^
          (if D.graph then -((p^f:ℕ):ℤ) else ((p^f:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) T.primalConjugator)⁻¹ := by
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p f A
      (algebraMap L A x)=algebraMap L A (qFrobeniusEquiv F L x) := by
    change (algebraMap L A x)^(p^f)=algebraMap L A (qFrobeniusEquiv F L x)
    rw [qFrobeniusEquiv_apply,hq,map_pow]
  have h := primal_chart F L D lower T A
    (SpecialLinearPolynomialActionsR8.scalarPower L p f A) hf t
  have ht : diagonalAction (Fin D.n) A
      (SpecialLinearPolynomialActionsR8.scalarPower L p f A) D.graph T.permutation t=
      (fun i=>t (T.permutation.symm i)^
        (if D.graph then -((p^f:ℕ):ℤ) else ((p^f:ℕ):ℤ))) := by
    funext i
    exact TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower
      (L:=L) (b:=D.graph) (A:=A) (p:=p) (k:=f) _
  rw [ht] at h
  exact h

include hq in
theorem dual_polynomial_chart (t : Fin D.n→Aˣ) :
    TypeATorusForwardConjugationR8.matrixWord L (Fin D.n) p f D.graph D.permutation.symm A
      (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator*diagonalUnit A (Fin D.n) t*
        (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) T.dualConjugator*
        diagonalUnit A (Fin D.n) (fun i=>t (T.permutation i)^
          (if D.graph then -((p^f:ℕ):ℤ) else ((p^f:ℕ):ℤ)))*
        (GeneralLinearGroup.map (algebraMap L A) T.dualConjugator)⁻¹ := by
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p f A
      (algebraMap L A x)=algebraMap L A (qFrobeniusEquiv F L x) := by
    change (algebraMap L A x)^(p^f)=algebraMap L A (qFrobeniusEquiv F L x)
    rw [qFrobeniusEquiv_apply,hq,map_pow]
  have h := dual_chart F L D lower T A
    (SpecialLinearPolynomialActionsR8.scalarPower L p f A) hf t
  have ht : diagonalAction (Fin D.n) A
      (SpecialLinearPolynomialActionsR8.scalarPower L p f A) D.graph T.permutation.symm t=
      (fun i=>t (T.permutation i)^
        (if D.graph then -((p^f:ℕ):ℤ) else ((p^f:ℕ):ℤ))) := by
    funext i
    exact TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower
      (L:=L) (b:=D.graph) (A:=A) (p:=p) (k:=f) _
  rw [ht] at h
  exact h

end OldPair
end Feit.TypeAOldTorusAllAlgebraR10
