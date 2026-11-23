import Feit.GeometricSourceCycleMatrixR6
import Feit.ScalarTorusNormDivisorsR3
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Literal cyclic coordinates for every genuine source profile. The
permutation rotates each actual cycle-degree block in the existing source
index equivalence. Forward and inverse fixed tuples, and the determinant
norm identity, are constructed without a supplied cycle enumeration. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceProfileCycleCoordinatesR7
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 ScalarTorusNormDivisorsR3

variable {T : Type*} [CommGroup T]

theorem rotate_iterate (φ : MulAut T) (r : ℕ) (hr : 0 < r)
    (x : fixedTorus φ r) (j : Fin r) :
    φ^[(finRotate r j).val] x.val = φ (φ^[j.val] x.val) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  by_cases hj : j = Fin.last r
  · subst j
    rw [finRotate_last]
    change x.val = φ (φ^[r] x.val)
    exact x.property.symm.trans (Function.iterate_succ_apply' φ r x.val)
  · rw [coe_finRotate_of_ne_last hj]
    exact Function.iterate_succ_apply' φ j.val x.val

def inverseFixed (φ : MulAut T) (r : ℕ) (x : fixedTorus φ r) :
    fixedTorus φ.symm r :=
  ⟨x.val, by
    have hi : Function.LeftInverse φ.symm φ := φ.symm_apply_apply
    have hh := hi.iterate r x.val
    change φ.symm^[r] x.val = x.val
    rw [x.property] at hh
    exact hh⟩

theorem cycle_norm (φ : MulAut T) (r : ℕ) (x : fixedTorus φ r) :
    (∏ j : Fin r, φ^[j.val] x.val) = (normTo φ r 1 (one_dvd r) x).val := by
  change (∏ j : Fin r, φ^[j.val] x.val) =
    FiniteTorusNormR3.normProduct (φ ^ 1) (r / 1) x.val
  simp only [pow_one, Nat.div_one, FiniteTorusNormR3.normProduct, aut_pow_apply]
  exact Fin.prod_univ_eq_prod_range (fun j => φ^[j] x.val) r

variable (φ : MulAut T) (m n : ℕ) [Finite (fixedTorus φ m)]
  (mu : Labels φ m ℂ n)

abbrev Index := Σ c : Cycle φ m n mu, Fin (cycleDegree φ m n mu c)

def rotation : Equiv.Perm (Index φ m n mu) :=
  Equiv.sigmaCongrRight (fun c => finRotate (cycleDegree φ m n mu c))

def permutation : Equiv.Perm (Fin n) :=
  (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm.trans
    ((rotation φ m n mu).trans (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu))

theorem permutation_index (c : Cycle φ m n mu) (j : Fin (cycleDegree φ m n mu c)) :
    permutation φ m n mu (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, j⟩) =
      GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
        ⟨c, finRotate (cycleDegree φ m n mu c) j⟩ := by
  simp only [permutation, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

def primalTuple (x : Torus φ m n mu) (i : Fin n) : T :=
  let z := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm i
  φ^[z.2.val] (x z.1).val

def dualTuple (s : Torus φ m n mu) (i : Fin n) : T :=
  let z := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm i
  φ.symm^[z.2.val] (s z.1).val

theorem primalTuple_index (x : Torus φ m n mu) (c : Cycle φ m n mu)
    (j : Fin (cycleDegree φ m n mu c)) :
    primalTuple φ m n mu x (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, j⟩) =
      φ^[j.val] (x c).val := by
  exact congrArg (fun z : Index φ m n mu => φ^[z.2.val] (x z.1).val)
    ((GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm_apply_apply ⟨c, j⟩)

theorem dualTuple_index (s : Torus φ m n mu) (c : Cycle φ m n mu)
    (j : Fin (cycleDegree φ m n mu c)) :
    dualTuple φ m n mu s (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, j⟩) =
      φ.symm^[j.val] (s c).val := by
  exact congrArg (fun z : Index φ m n mu => φ.symm^[z.2.val] (s z.1).val)
    ((GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm_apply_apply ⟨c, j⟩)

theorem primalTuple_fixed (x : Torus φ m n mu) (i : Fin n) :
    primalTuple φ m n mu x (permutation φ m n mu i) = φ (primalTuple φ m n mu x i) := by
  obtain ⟨⟨c, j⟩, rfl⟩ := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).surjective i
  rw [permutation_index, primalTuple_index, primalTuple_index]
  exact rotate_iterate φ _ (cycleDegree_pos φ m n mu c) (x c) j

theorem dualTuple_fixed (s : Torus φ m n mu) (i : Fin n) :
    φ (dualTuple φ m n mu s (permutation φ m n mu i)) = dualTuple φ m n mu s i := by
  obtain ⟨⟨c, j⟩, rfl⟩ := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).surjective i
  rw [permutation_index, dualTuple_index, dualTuple_index]
  have hh := rotate_iterate φ.symm _ (cycleDegree_pos φ m n mu c)
    (inverseFixed φ _ (s c)) j
  change φ.symm^[(finRotate _ j).val] (s c).val = φ.symm (φ.symm^[j.val] (s c).val) at hh
  rw [hh, φ.apply_symm_apply]

theorem primalTuple_norm (x : Torus φ m n mu) :
    (∏ i : Fin n, primalTuple φ m n mu x i) =
      ∏ c : Cycle φ m n mu, (normTo φ (cycleDegree φ m n mu c) 1 (one_dvd _) (x c)).val := by
  calc
    _ = ∏ z : Index φ m n mu, φ^[z.2.val] (x z.1).val :=
      (Fintype.prod_equiv (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu)
        (fun z => φ^[z.2.val] (x z.1).val) (primalTuple φ m n mu x)
        (fun z => (primalTuple_index φ m n mu x z.1 z.2).symm)).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl (fun c _ => cycle_norm φ _ (x c))

end Feit.GeometricSourceProfileCycleCoordinatesR7
