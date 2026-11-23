import Feit.FiniteInvolutionSeparatingWeightsR6
import Mathlib.Algebra.CharP.Two

/-! Original D1 zero-root calculation in characteristic two. Y indexes the
distinct actual eigenvalues and pi is inversion on those labels. Reuse the
retained separating weights; no new weight construction is required. The
two signed type-D root tests are proved exactly. Actual quadratic spectral
decomposition, cocharacter realization/isogeny lattice and proper rational
Levi conclusions remain separate original geometric obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalEigenWeightsR49
open FiniteInvolutionSeparatingWeightsR6

theorem original_eigenvalue_weights
    {K Y : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1) :
    ∃ w : Y → ℤ,
      (∀ y, w (pi y) = -w y) ∧
      (∀ y, w y=0 ↔ eigenvalue y=1) ∧
      (∀ y z, w y-w z=0 ↔ eigenvalue y=eigenvalue z) ∧
      (∀ y z, w y+w z=0 ↔ eigenvalue y*eigenvalue z=1) ∧
      ∃ y, 0<w y := by
  have hpi : Function.Involutive pi := by
    intro y
    apply hinj
    rw [hinverse,hinverse,inv_inv]
  have hfixed (y : Y) : pi y=y ↔ eigenvalue y=1 := by
    constructor
    · intro hy
      have hi : (eigenvalue y)⁻¹=eigenvalue y := by
        rw [←hinverse,hy]
      have hp : eigenvalue y*eigenvalue y=1 := by
        calc
          eigenvalue y*eigenvalue y=eigenvalue y*(eigenvalue y)⁻¹ :=
            congrArg (fun z => eigenvalue y*z) hi.symm
          _=1 := mul_inv_cancel _
      have hs : (eigenvalue y : K)^2=1 := by
        simpa only [pow_two,Units.val_mul,Units.val_one] using
          congrArg (fun x : Kˣ => (x : K)) hp
      apply Units.ext
      rcases sq_eq_one_iff.mp hs with h | h
      · exact h
      · simpa only [CharTwo.neg_eq,Units.val_one] using h
    · intro hy
      apply hinj
      rw [hinverse,hy,inv_one]
  let w : Y → ℤ := weights Y pi
  have hreversal (y : Y) : w (pi y) = -w y := weights_reverse Y pi hpi y
  have hzero (y : Y) : w y=0 ↔ eigenvalue y=1 :=
    (weights_zero_iff Y pi y).trans (hfixed y)
  have hequal (y z : Y) : w y=w z ↔ eigenvalue y=eigenvalue z := by
    constructor
    · intro h
      rcases (weights_eq_iff Y pi y z).mp h with h | ⟨hy,hz⟩
      · exact congrArg eigenvalue h
      · rw [(hfixed y).mp hy,(hfixed z).mp hz]
    · intro h
      exact congrArg w (hinj h)
  refine ⟨w,hreversal,hzero,?_,?_,?_⟩
  · intro y z
    exact sub_eq_zero.trans (hequal y z)
  · intro y z
    constructor
    · intro h
      have hw : w y=w (pi z) := by rw [hreversal];omega
      have hv := (hequal y (pi z)).mp hw
      rw [hinverse] at hv
      rw [hv,inv_mul_cancel]
    · intro h
      have hv : eigenvalue y=eigenvalue (pi z) := by
        rw [hinverse]
        calc
          eigenvalue y=eigenvalue y*eigenvalue z*(eigenvalue z)⁻¹ := by group
          _=(eigenvalue z)⁻¹ := by rw [h,one_mul]
      have hw := (hequal y (pi z)).mpr hv
      rw [hreversal] at hw
      omega
  · apply exists_positive Y pi hpi
    obtain ⟨y,hy⟩ := hnontrivial
    exact ⟨y,mt (hfixed y).mp hy⟩

#check original_eigenvalue_weights
end Feit.EvenDOriginalEigenWeightsR49
