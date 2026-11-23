import Feit.TypeAOldTorusResidualR10
import Feit.TypeAOldTorusFramesR10
import Feit.TypeAMonomialFieldTransportR10
import Feit.TypeAMatrixWordReturnR9
import Feit.TypeACorrectedWordPointsR9
import Feit.TypeACyclicFixedEquivR10
import Feit.MatrixFrobeniusFiniteFieldR6

/-! WORK ONLY. Every supplied old torus pair gives actual closing monomial
residuals for its forward and inverse field frames. Both diagonal factors are
retained. The common closing torus label is Tv*v^(-m), while the raw ambient
closing label is E*v^(-m). No E/v/Tv commutation or coverage premise is used. -/
noncomputable section
namespace Feit.TypeAOldTorusClosingResidualR10
open Matrix MatrixPermutationConjugationR3 ClassicalConcreteTorusBaseChangeR8
open WeightCentralizerFrobeniusPowerR6 StandardUnitaryMatrixActionsR7
open ClassicalBlockRationalDLInterfaceR7 TypeAPrimeGraphWrapChartsR9
open TypeACyclicFixedEquivR10

section Residual
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (E Tv : Equiv.Perm I) (epsilon : Bool) (sigma : L≃+*L)
  (C : GeneralLinearGroup I L) (d : I→Lˣ)

private theorem full_residual
    (h : C⁻¹*permutationUnit L E*matrixAction L sigma epsilon C=
      diagonalUnit L I d*permutationUnit L Tv) :
    C⁻¹*ambient I L E epsilon sigma C=
      diagonalUnit L I d*permutationUnit L (Tv*E⁻¹) := by
  rw [TypeARecursiveLeviFramesR9.ambient_eq_frobenius]
  change C⁻¹*(permutationUnit L E*
    MatrixSemilinearBaseChangeR8.word I L sigma.toRingHom epsilon C*
      (permutationUnit L E)⁻¹)=_
  rw [MatrixSemilinearBaseChangeR8.word_field]
  calc
    _ = (C⁻¹*permutationUnit L E*matrixAction L sigma epsilon C)*
      (permutationUnit L E)⁻¹ := by group
    _ = _ := by rw [h]; simp only [permutationUnit,map_mul,map_inv,mul_assoc]

private theorem monomial_right (t u : Equiv.Perm I) :
    (diagonalUnit L I d*permutationUnit L t)*permutationUnit L u=
      diagonalUnit L I d*permutationUnit L (t*u) := by
  simp only [permutationUnit,map_mul,mul_assoc]
end Residual

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (m k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (hcard : Nat.card F=p^(k*(m+1)))

include hcard in
theorem primal_return (C : MatrixGL L D.n) :
    ambient (Fin D.n) L (D.permutation*(v^m)⁻¹) (wrapGraph (m+1) b D.graph)
      (iterateFrobeniusEquiv L p k)
      (((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m) C)=
        matrixFrobenius F L D.n D.permutation D.graph C := by
  rw [power_apply]
  have hf : (ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k) :
      MatrixGL L D.n→MatrixGL L D.n)=
      TypeATorusForwardConjugationR8.matrixWord L (Fin D.n) p k b v L :=
    funext (TypeACorrectedWordPointsR9.ambient_polynomial (Fin D.n) L p k b v)
  rw [hf,TypeACorrectedWordPointsR9.ambient_polynomial,
    TypeAMatrixWordReturnR9.primal_return]
  unfold matrixFrobenius
  rw [MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p (k*(m+1)) hcard,
    TypeACorrectedWordPointsR9.ambient_polynomial]

include hcard in
theorem dual_return (C : MatrixGL L D.n) :
    ((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m)
      (ambient (Fin D.n) L (D.permutation*(v^m)⁻¹).symm (wrapGraph (m+1) b D.graph)
        (iterateFrobeniusEquiv L p k) C)=
      matrixFrobenius F L D.n D.permutation.symm D.graph C := by
  rw [power_apply]
  have hf : (ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k) :
      MatrixGL L D.n→MatrixGL L D.n)=
      TypeATorusForwardConjugationR8.matrixWord L (Fin D.n) p k b v.symm L :=
    funext (TypeACorrectedWordPointsR9.ambient_polynomial (Fin D.n) L p k b v.symm)
  rw [hf,TypeACorrectedWordPointsR9.ambient_polynomial,
    TypeAMatrixWordReturnR9.dual_return]
  unfold matrixFrobenius
  rw [MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p (k*(m+1)) hcard,
    TypeACorrectedWordPointsR9.ambient_polynomial]

variable (lower : Bool) (T : TorusPair F L D lower)

include hcard in
theorem primal_closing_residual : ∃d : Fin D.n→Lˣ,
    T.primalConjugator⁻¹*
      ambient (Fin D.n) L (D.permutation*(v^m)⁻¹) (wrapGraph (m+1) b D.graph)
        (iterateFrobeniusEquiv L p k)
        (((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m) T.primalConjugator)=
      diagonalUnit L (Fin D.n) d*permutationUnit L (T.permutation*D.permutation⁻¹) := by
  obtain ⟨d,hd⟩ := TypeAOldTorusResidualR10.primal_residual
    (F:=F) (L:=L) (D:=D) (lower:=lower) (T:=T)
  refine ⟨d,?_⟩
  rw [primal_return F L p D m k b v hcard]
  exact full_residual (Fin D.n) L D.permutation T.permutation D.graph
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) T.primalConjugator d hd

include hcard in
theorem dual_closing_residual : ∃d : Fin D.n→Lˣ,
    (((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m).symm
      T.dualConjugator)⁻¹*
      ambient (Fin D.n) L (D.permutation*(v^m)⁻¹).symm (wrapGraph (m+1) b D.graph)
        (iterateFrobeniusEquiv L p k) T.dualConjugator=
      diagonalUnit L (Fin D.n) d*
        permutationUnit L ((v^m)*(T.permutation⁻¹*D.permutation)*(v^m)⁻¹) := by
  obtain ⟨d,hd⟩ := TypeAOldTorusResidualR10.dual_residual
    (F:=F) (L:=L) (D:=D) (lower:=lower) (T:=T)
  have hr := full_residual (Fin D.n) L D.permutation.symm T.permutation.symm D.graph
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) T.dualConjugator d hd
  change T.dualConjugator⁻¹*matrixFrobenius F L D.n D.permutation.symm D.graph
    T.dualConjugator=diagonalUnit L (Fin D.n) d*
      permutationUnit L (T.permutation⁻¹*D.permutation) at hr
  let a := ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k)
  have hh := congrArg (a^m).symm hr
  rw [map_mul,map_inv,←dual_return F L p D m k b v hcard] at hh
  change ((a^m).symm T.dualConjugator)⁻¹*
      (a^m).symm ((a^m) (_))=_ at hh
  rw [MulEquiv.symm_apply_apply] at hh
  have hm := TypeAMonomialFieldTransportR10.inverse_power_monomial
    (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k) m d
      (T.permutation⁻¹*D.permutation)
  change (a^m).symm (diagonalUnit L (Fin D.n) d*
      permutationUnit L (T.permutation⁻¹*D.permutation))=_ at hm
  rw [hm] at hh
  refine ⟨(TypeAProjectiveDiagonalEmbeddingR8.tupleAction (Fin D.n) L (v.symm^m)
    (ScalarLabelOptionalFieldR7.unitAction L (WeightCentralizerActionPowersR7.powerGraph b m)
      ((iterateFrobeniusEquiv L p k)^m))).symm d,?_⟩
  have hv : (v.symm)^m=(v^m)⁻¹ := inv_pow v m
  have he : ((v.symm)^m)⁻¹*(T.permutation⁻¹*D.permutation)*(v.symm)^m=
      (v^m)*(T.permutation⁻¹*D.permutation)*(v^m)⁻¹ := by rw [hv,inv_inv]
  rw [he] at hh
  exact hh

include hcard in
theorem primal_closing_label : ∃d : Fin D.n→Lˣ,
    (T.primalConjugator⁻¹*
      ambient (Fin D.n) L (D.permutation*(v^m)⁻¹) (wrapGraph (m+1) b D.graph)
        (iterateFrobeniusEquiv L p k)
        (((ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k))^m) T.primalConjugator))*
      permutationUnit L (D.permutation*(v^m)⁻¹)=
        diagonalUnit L (Fin D.n) d*permutationUnit L (T.permutation*(v^m)⁻¹) := by
  obtain ⟨d,hd⟩ := primal_closing_residual F L p D m k b v hcard lower T
  refine ⟨d,?_⟩
  rw [hd,monomial_right]
  rw [TypeAOldTorusFramesR10.primal_wrap_permutation]

include hcard in
theorem dual_closing_label : ∃d : Fin D.n→Lˣ,
    ((((ambient (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^m).symm
      T.dualConjugator)⁻¹*
      ambient (Fin D.n) L (D.permutation*(v^m)⁻¹).symm (wrapGraph (m+1) b D.graph)
        (iterateFrobeniusEquiv L p k) T.dualConjugator)*
      permutationUnit L (D.permutation*(v^m)⁻¹)⁻¹=
        diagonalUnit L (Fin D.n) d*permutationUnit L (T.permutation*(v^m)⁻¹)⁻¹ := by
  obtain ⟨d,hd⟩ := dual_closing_residual F L p D m k b v hcard lower T
  refine ⟨d,?_⟩
  rw [hd,monomial_right]
  rw [TypeAOldTorusFramesR10.dual_wrap_permutation]

end Feit.TypeAOldTorusClosingResidualR10
