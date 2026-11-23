import Feit.StandardRegularNormEmbeddingR8

/-! Literal matrix residuals of a mixed graph/field word in a fixed frame.
The residual factor is arbitrary; no diagonal or torus-normalizing property
is asserted. The source applications supply each displayed matrix equation. -/
noncomputable section
namespace Feit.MatrixMixedResidualR9
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open CorrectedAutomorphismNormR6 MatrixPrimeFrobeniusR6

theorem norm_fixed {G : Type*} [Group G] (a : MulAut G) (y : G)
    (hy : a y=y) (m : ℕ) : orderedNorm a y m=y^m := by
  induction m with
  | zero => simp only [orderedNorm_zero,pow_zero]
  | succ m ih => rw [orderedNorm_succ,ih,map_pow,hy,pow_succ']

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem coefficient_norm (C Y : GeneralLinearGroup I L) (v : Equiv.Perm I)
    (k m : ℕ)
    (hY : Y=C*permutationUnit L v*(matrixAction L (iterateFrobeniusEquiv L p k) false C)⁻¹) :
    orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) false) Y m=
      C*permutationUnit L (v^m)*(matrixAction L (iterateFrobeniusEquiv L p (k*m)) false C)⁻¹ := by
  rw [hY,norm_coboundary,norm_fixed _ _ (matrixAction_permutation L _ false v)]
  have hp : (matrixAction L (I:=I) (iterateFrobeniusEquiv L p k) false)^m=
      matrixAction L (iterateFrobeniusEquiv L p (k*m)) false :=
    coefficient_power I L p k m
  rw [hp]
  congr 2
  exact (map_pow ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits) v m).symm

theorem zero_then_coefficient (b : Bool) (k m : ℕ) :
    matrixAction L (I:=I) (iterateFrobeniusEquiv L p 0) b *
      matrixAction L (iterateFrobeniusEquiv L p (k*m)) false=
        matrixAction L (iterateFrobeniusEquiv L p (k*m)) b := by
  cases b
  · change coefficientFrobenius I L p 0*coefficientFrobenius I L p (k*m)=_
    rw [coefficient_zero,one_mul]
    rfl
  · change (MatrixGraphFrobeniusR3.inverseTranspose*coefficientFrobenius I L p 0)*
        coefficientFrobenius I L p (k*m)=_
    rw [coefficient_zero,mul_one]
    rfl

theorem mixed_residual (C R Z Jl Jt Ya : GeneralLinearGroup I L)
    (vt va : Equiv.Perm I) (b : Bool) (k m : ℕ)
    (hl : Jl=C*R*C⁻¹)
    (ht : Jt=C*permutationUnit L vt*(matrixAction L (iterateFrobeniusEquiv L p 0) b C)⁻¹)
    (ha : Ya=C*permutationUnit L va*(matrixAction L (iterateFrobeniusEquiv L p k) false C)⁻¹)
    (hz : Z=Jl*Jt*matrixAction L (iterateFrobeniusEquiv L p 0) b
      (orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) false) Ya m)) :
    C⁻¹*Z*matrixAction L (iterateFrobeniusEquiv L p (k*m)) b C=
      R*permutationUnit L (vt*va^m) := by
  rw [hz,coefficient_norm I L p C Ya va k m ha,hl,ht,map_mul,map_mul,map_inv,
    matrixAction_permutation]
  have hc := congrArg (fun a : MulAut (GeneralLinearGroup I L)=>a C)
    (zero_then_coefficient I L p b k m)
  change matrixAction L (iterateFrobeniusEquiv L p 0) b
      (matrixAction L (iterateFrobeniusEquiv L p (k*m)) false C)=
    matrixAction L (iterateFrobeniusEquiv L p (k*m)) b C at hc
  rw [hc]
  have hp : permutationUnit L (vt*va^m)=permutationUnit L vt*permutationUnit L (va^m) :=
    map_mul ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits) vt (va^m)
  rw [hp]
  group

end Feit.MatrixMixedResidualR9
