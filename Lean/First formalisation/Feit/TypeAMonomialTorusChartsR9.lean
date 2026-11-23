import Feit.TypeAProjectiveInnerChartsR8
import Feit.ClassicalConcreteTorusBaseChangeR8

/-! Literal monomial residuals imply the actual all-ring torus chart square.
The residual is a concrete matrix equality, not the desired torus equation.
All inner corrections remain in that residual. No normalizer existence,
paired-source recognition or published toral input is assumed here. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAMonomialTorusChartsR9
open MatrixPermutationConjugationR3 ClassicalConcreteTorusBaseChangeR8
variable (I A : Type) [Fintype I] [DecidableEq I] [CommRing A]

def unitOperation (f : A →+* A) (b : Bool) (u : Aˣ) : Aˣ :=
  if b then (Units.map f.toMonoidHom u)⁻¹ else Units.map f.toMonoidHom u

def diagonalAction (f : A →+* A) (b : Bool) (e : Equiv.Perm I)
    (t : I → Aˣ) : I → Aˣ := fun i => unitOperation A f b (t (e.symm i))

theorem diagonal_mul (u t : I → Aˣ) :
    diagonalUnit A I u * diagonalUnit A I t = diagonalUnit A I (u*t) := by
  apply Units.ext
  exact (Matrix.diagonal_mul_diagonal _ _)

theorem diagonal_conjugation (u t : I → Aˣ) :
    diagonalUnit A I u * diagonalUnit A I t * (diagonalUnit A I u)⁻¹ =
      diagonalUnit A I t := by
  have hc : diagonalUnit A I u * diagonalUnit A I t =
      diagonalUnit A I t * diagonalUnit A I u := by
    rw [diagonal_mul,diagonal_mul,mul_comm u t]
  rw [hc,mul_assoc,mul_inv_cancel,mul_one]

theorem permutation_diagonal (e : Equiv.Perm I) (t : I → Aˣ) :
    permutationUnit A e * diagonalUnit A I t * (permutationUnit A e)⁻¹ =
      diagonalUnit A I (fun i => t (e.symm i)) := by
  rw [← reindex_units_eq_conjugation]
  apply Units.ext
  ext i j
  simp [diagonalUnit,Matrix.reindex_apply,Matrix.diagonal_apply,e.symm.injective.eq_iff]

theorem monomial_diagonal (w : Equiv.Perm I) (d t : I → Aˣ) :
    (diagonalUnit A I d * permutationUnit A w) * diagonalUnit A I t *
      (diagonalUnit A I d * permutationUnit A w)⁻¹ =
        diagonalUnit A I (fun i => t (w.symm i)) := by
  calc
    _ = diagonalUnit A I d *
      (permutationUnit A w * diagonalUnit A I t * (permutationUnit A w)⁻¹) *
        (diagonalUnit A I d)⁻¹ := by group
    _ = _ := by rw [permutation_diagonal,diagonal_conjugation]

theorem word_diagonal (f : A →+* A) (b : Bool) (t : I → Aˣ) :
    MatrixSemilinearBaseChangeR8.word I A f b (diagonalUnit A I t) =
      diagonalUnit A I (fun i => unitOperation A f b (t i)) := by
  cases b
  · apply Units.ext
    ext i j
    change f (if i=j then (t i:A) else 0) = if i=j then f (t i:A) else 0
    by_cases h : i=j <;> simp [h]
  · apply Units.ext
    ext i j
    change f (if j=i then (↑((t j)⁻¹):A) else 0) =
      if i=j then f (↑((t i)⁻¹):A) else 0
    by_cases h : i=j
    · subst j
      simp
    · simp [h,Ne.symm h]

theorem frobenius_diagonal (f : A →+* A) (b : Bool) (e : Equiv.Perm I)
    (t : I → Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius I A f b e (diagonalUnit A I t) =
      diagonalUnit A I (diagonalAction I A f b e t) := by
  change permutationUnit A e * MatrixSemilinearBaseChangeR8.word I A f b
    (diagonalUnit A I t) * (permutationUnit A e)⁻¹ = _
  rw [word_diagonal,permutation_diagonal]
  rfl

/-- The total local torus permutation is residual permutation times the
literal matrix-word permutation, including at the wrap. -/
theorem residual_chart (f : A →+* A) (b : Bool) (e w : Equiv.Perm I)
    (Y Csource Ctarget : GeneralLinearGroup I A) (d : I → Aˣ)
    (hres : Ctarget⁻¹ * Y * MatrixSemilinearBaseChangeR8.frobenius I A f b e Csource =
      diagonalUnit A I d * permutationUnit A w) (t : I → Aˣ) :
    Y * MatrixSemilinearBaseChangeR8.frobenius I A f b e
      (Csource * diagonalUnit A I t * Csource⁻¹) * Y⁻¹ =
      Ctarget * diagonalUnit A I (diagonalAction I A f b (w*e) t) * Ctarget⁻¹ := by
  rw [TypeAProjectiveInnerChartsR8.all_ring_conjugation,frobenius_diagonal]
  have hh : Y * MatrixSemilinearBaseChangeR8.frobenius I A f b e Csource =
      Ctarget * (diagonalUnit A I d * permutationUnit A w) := by
    rw [←hres]
    group
  rw [hh]
  calc
    _ = Ctarget * ((diagonalUnit A I d * permutationUnit A w) *
      diagonalUnit A I (diagonalAction I A f b e t) *
        (diagonalUnit A I d * permutationUnit A w)⁻¹) * Ctarget⁻¹ := by group
    _ = _ := by rw [monomial_diagonal]; rfl

end Feit.TypeAMonomialTorusChartsR9
