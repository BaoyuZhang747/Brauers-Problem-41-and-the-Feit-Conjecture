import Feit.TypeAMonomialTorusChartsR9
import Feit.TypeATorusForwardConjugationR8

/-! A base-field monomial residual gives the same literal torus chart square
on every commutative algebra. Positive polynomial Frobenius and the graph
involution stay forward maps. No desired torus square is an input. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAMonomialTorusBaseChangeR9
open MatrixPermutationConjugationR3 ClassicalConcreteTorusBaseChangeR8
open TypeAMonomialTorusChartsR9
variable (I : Type) [Fintype I] [DecidableEq I]

theorem diagonal_map (A B : Type) [CommRing A] [CommRing B]
    (a : A →+* B) (t : I → Aˣ) :
    GeneralLinearGroup.map a (diagonalUnit A I t)=
      diagonalUnit B I (fun i => Units.map a.toMonoidHom (t i)) := by
  apply Units.ext
  ext i j
  by_cases h : i=j <;> simp [diagonalUnit,h]

theorem frobenius_natural (A B : Type) [CommRing A] [CommRing B]
    (f : A →+* A) (g : B →+* B) (a : A →+* B)
    (ha : ∀x,g (a x)=a (f x)) (b : Bool) (e : Equiv.Perm I)
    (C : GeneralLinearGroup I A) :
    MatrixSemilinearBaseChangeR8.frobenius I B g b e (GeneralLinearGroup.map a C)=
      GeneralLinearGroup.map a (MatrixSemilinearBaseChangeR8.frobenius I A f b e C) := by
  change permutationUnit B e * MatrixSemilinearBaseChangeR8.word I B g b
    (GeneralLinearGroup.map a C) * (permutationUnit B e)⁻¹ =
      GeneralLinearGroup.map a (permutationUnit A e *
        MatrixSemilinearBaseChangeR8.word I A f b C * (permutationUnit A e)⁻¹)
  rw [map_mul,map_mul,map_inv,MatrixSemilinearBaseChangeR8.permutation_map,
    MatrixSemilinearBaseChangeR8.word_natural I A B f g a ha b C]

variable (L : Type) [Field L] (f : L →+* L) (b : Bool) (e w : Equiv.Perm I)
variable (Y Csource Ctarget : GeneralLinearGroup I L) (d : I → Lˣ)
variable (hres : Ctarget⁻¹ * Y * MatrixSemilinearBaseChangeR8.frobenius I L f b e Csource =
  diagonalUnit L I d * permutationUnit L w)
variable (A : Type) [CommRing A] [Algebra L A] (g : A →+* A)
variable (hg : ∀x,g (algebraMap L A x)=algebraMap L A (f x))

include hres hg in
theorem base_residual :
    (GeneralLinearGroup.map (algebraMap L A) Ctarget)⁻¹ *
      GeneralLinearGroup.map (algebraMap L A) Y *
        MatrixSemilinearBaseChangeR8.frobenius I A g b e
          (GeneralLinearGroup.map (algebraMap L A) Csource) =
      diagonalUnit A I (fun i => Units.map (algebraMap L A).toMonoidHom (d i)) *
        permutationUnit A w := by
  rw [frobenius_natural I L A f g (algebraMap L A) hg b e Csource]
  have h := congrArg (GeneralLinearGroup.map (algebraMap L A)) hres
  simpa only [map_mul,map_inv,diagonal_map,MatrixSemilinearBaseChangeR8.permutation_map] using h

include hres hg in
theorem base_chart (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A) Y *
      MatrixSemilinearBaseChangeR8.frobenius I A g b e
        (GeneralLinearGroup.map (algebraMap L A) Csource * diagonalUnit A I t *
          (GeneralLinearGroup.map (algebraMap L A) Csource)⁻¹) *
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) Ctarget *
      diagonalUnit A I (diagonalAction I A g b (w*e) t) *
      (GeneralLinearGroup.map (algebraMap L A) Ctarget)⁻¹ :=
  residual_chart I A g b e w _ _ _ _
    (base_residual I L f b e w Y Csource Ctarget d hres A g hg) t

section Polynomial
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)

theorem unitOperation_scalarPower (u : Aˣ) :
    unitOperation A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b u =
      u ^ (if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ)) := by
  have hp : Units.map
      (SpecialLinearPolynomialActionsR8.scalarPower L p k A).toMonoidHom u=u^(p^k) := by
    apply Units.ext
    rfl
  cases b <;> simp only [unitOperation, Bool.false_eq_true, ↓reduceIte, hp, zpow_neg, zpow_natCast]

theorem polynomial_chart_units
    (hpoly : Ctarget⁻¹ * Y * TypeATorusForwardConjugationR8.matrixWord L I p k b e L Csource =
      diagonalUnit L I d * permutationUnit L w) (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A) Y *
      TypeATorusForwardConjugationR8.matrixWord L I p k b e A
        (GeneralLinearGroup.map (algebraMap L A) Csource * diagonalUnit A I t *
          (GeneralLinearGroup.map (algebraMap L A) Csource)⁻¹) *
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) Ctarget *
      diagonalUnit A I (diagonalAction I A
        (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b (w*e) t) *
      (GeneralLinearGroup.map (algebraMap L A) Ctarget)⁻¹ := by
  apply base_chart I L (SpecialLinearPolynomialActionsR8.scalarPower L p k L)
    b e w Y Csource Ctarget d hpoly A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A)
  intro x
  exact (map_pow (algebraMap L A) x (p^k)).symm

theorem polynomial_chart
    (hpoly : Ctarget⁻¹ * Y * TypeATorusForwardConjugationR8.matrixWord L I p k b e L Csource =
      diagonalUnit L I d * permutationUnit L w) (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A) Y *
      TypeATorusForwardConjugationR8.matrixWord L I p k b e A
        (GeneralLinearGroup.map (algebraMap L A) Csource * diagonalUnit A I t *
          (GeneralLinearGroup.map (algebraMap L A) Csource)⁻¹) *
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) Ctarget *
      diagonalUnit A I (fun i => t ((w*e).symm i) ^
        (if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ))) *
      (GeneralLinearGroup.map (algebraMap L A) Ctarget)⁻¹ := by
  have hg' (x : L) :
      SpecialLinearPolynomialActionsR8.scalarPower L p k A (algebraMap L A x)=
        algebraMap L A (SpecialLinearPolynomialActionsR8.scalarPower L p k L x) := by
    exact (map_pow (algebraMap L A) x (p^k)).symm
  have h := base_chart I L (SpecialLinearPolynomialActionsR8.scalarPower L p k L)
    b e w Y Csource Ctarget d hpoly A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) hg' t
  have ht : diagonalAction I A
      (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b (w*e) t =
      (fun i => t ((w*e).symm i) ^
        (if b then -((p^k:ℕ):ℤ) else ((p^k:ℕ):ℤ))) := by
    funext i
    exact unitOperation_scalarPower (L:=L) (b:=b) (A:=A) (p:=p) (k:=k) _
  rw [ht] at h
  exact h

end Polynomial
end Feit.TypeAMonomialTorusBaseChangeR9
