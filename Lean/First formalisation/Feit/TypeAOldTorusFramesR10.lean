import Feit.TypeAMonomialTorusBaseChangeR9
import Feit.TypeARecursiveLeviFramesR9

/-! WORK ONLY. Pure field forward/inverse propagation retains the original
conjugator and SAME lower Levi. The internal torus label remains e; no right
permutation-matrix factor is inserted. Every test-algebra arrow stays forward.
The closing permutation calculations retain the literal order of E,v,Tv.
Actual old-pair closing residuals and the native cyclic TorusPair assembly
remain separate consumers. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldTorusFramesR10
open Matrix WeightCentralizerFrobeniusPowerR6
open ClassicalConcreteTorusBaseChangeR8 TypeAMonomialTorusChartsR9
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (e : Equiv.Perm I) (b : Bool) (f : L≃+*L)
  (C : GeneralLinearGroup I L)

def forward (j : ℕ) : GeneralLinearGroup I L :=
  (ambient I L e b f)^[j] C

def backward (j : ℕ) : GeneralLinearGroup I L :=
  (ambient I L e.symm b f).symm^[j] C

@[simp] theorem forward_zero : forward I L e b f C 0=C := rfl
@[simp] theorem backward_zero : backward I L e b f C 0=C := rfl

theorem forward_step (j : ℕ) :
    ambient I L e b f (forward I L e b f C j)=
      forward I L e b f C (j+1) := by
  exact (Function.iterate_succ_apply' (ambient I L e b f) j C).symm

theorem backward_step (j : ℕ) :
    ambient I L e.symm b f (backward I L e b f C (j+1))=
      backward I L e b f C j := by
  change ambient I L e.symm b f ((ambient I L e.symm b f).symm^[j+1] C)=_
  rw [Function.iterate_succ_apply',MulEquiv.apply_symm_apply]
  rfl

variable (w : I→ℤ) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)
  (hC : C∈GeneralLinearWeightCentralizerR6.centralizer I w L)

include he hC in
theorem forward_mem (j : ℕ) :
    forward I L e b f C j∈GeneralLinearWeightCentralizerR6.centralizer I w L := by
  induction j with
  | zero => exact hC
  | succ j ih =>
    rw [←forward_step]
    exact (ambient_mem I L w e he b f _).mpr ih

include he hC in
theorem backward_mem (j : ℕ) :
    backward I L e b f C j∈GeneralLinearWeightCentralizerR6.centralizer I w L := by
  have hi : ∀i j,w (e.symm i)=w (e.symm j) ↔ w i=w j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (he (e.symm i) (e.symm j)).symm
  induction j with
  | zero => exact hC
  | succ j ih =>
    apply (ambient_mem I L w e.symm hi b f _).mp
    rw [backward_step]
    exact ih

variable (A : Type) [CommRing A] [Algebra L A] (a : A→+*A)
  (ha : ∀x,a (algebraMap L A x)=algebraMap L A (f x))

include ha in
private theorem image_chart (u : I→Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius I A a b e
      (GeneralLinearGroup.map (algebraMap L A) C*diagonalUnit A I u*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (ambient I L e b f C)*
        diagonalUnit A I (diagonalAction I A a b e u)*
        (GeneralLinearGroup.map (algebraMap L A) (ambient I L e b f C))⁻¹ := by
  rw [map_mul,map_mul,map_inv,frobenius_diagonal,
    TypeAMonomialTorusBaseChangeR9.frobenius_natural I L A f.toRingHom a
      (algebraMap L A) ha b e C,
    ←TypeARecursiveLeviFramesR9.ambient_eq_frobenius]

include ha in
theorem forward_chart (j : ℕ) (u : I→Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius I A a b e
      (GeneralLinearGroup.map (algebraMap L A) (forward I L e b f C j)*
        diagonalUnit A I u*
        (GeneralLinearGroup.map (algebraMap L A) (forward I L e b f C j))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (forward I L e b f C (j+1))*
        diagonalUnit A I (diagonalAction I A a b e u)*
        (GeneralLinearGroup.map (algebraMap L A) (forward I L e b f C (j+1)))⁻¹ := by
  have h := image_chart I L e b f (forward I L e b f C j) A a ha u
  rw [forward_step] at h
  exact h

include ha in
theorem backward_chart (j : ℕ) (u : I→Aˣ) :
    MatrixSemilinearBaseChangeR8.frobenius I A a b e.symm
      (GeneralLinearGroup.map (algebraMap L A) (backward I L e b f C (j+1))*
        diagonalUnit A I u*
        (GeneralLinearGroup.map (algebraMap L A) (backward I L e b f C (j+1)))⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) (backward I L e b f C j)*
        diagonalUnit A I (diagonalAction I A a b e.symm u)*
        (GeneralLinearGroup.map (algebraMap L A) (backward I L e b f C j))⁻¹ := by
  have h := image_chart I L e.symm b f (backward I L e b f C (j+1)) A a ha u
  rw [backward_step] at h
  exact h

/-- Residual times raw closing word, with no E/v/Tv commutation. -/
theorem primal_wrap_permutation (E Tv : Equiv.Perm I) (m : ℕ) :
    (Tv*E⁻¹)*(E*(e^m)⁻¹)=Tv*(e^m)⁻¹ := by group

/-- The opposite residual times the inverse raw closing word. -/
theorem dual_wrap_permutation (E Tv : Equiv.Perm I) (m : ℕ) :
    ((e^m)*(Tv⁻¹*E)*(e^m)⁻¹)*(E*(e^m)⁻¹)⁻¹=
      (Tv*(e^m)⁻¹)⁻¹ := by group

end Feit.TypeAOldTorusFramesR10
