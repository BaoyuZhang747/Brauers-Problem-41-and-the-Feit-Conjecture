import Feit.E7MixedQuotientCocycleR48
import Feit.ProjectiveMatrixDualityR2
import Mathlib.GroupTheory.SemidirectProduct

/-! Literal upper projective matrices for exc:e7-mixed-factor-extension.
From the SAME R, field matrix T and one generator covariance equation,
construct P(d phi^k)=R(d)T^k and derive its positive factor law. The original
matrix covariance and quotient interpretation remain separately identifiable
source/representation steps; no projective multiplication law is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedUpperProjectiveR49
open E7MixedQuotientCocycleR48 ProjectiveMatrixDuality

variable {D K : Type*} [Group D] [Field K]
  (f : ℕ) [NeZero f] (act : Cf f →* MulAut D)
  {r : ℕ} (R : D →* (Matrix (Fin r) (Fin r) K)ˣ)
  (T : (Matrix (Fin r) (Fin r) K)ˣ) (hTf : T^f=1)
  (lambda : D →* Kˣ)

abbrev fieldGenerator : Cf f := Multiplicative.ofAdd (1 : ZMod f)

theorem generator_pow (c : Cf f) : fieldGenerator f ^ c.toAdd.val = c := by
  apply Multiplicative.toAdd.injective
  change (c.toAdd.val : ℕ) • (1 : ZMod f) = c.toAdd
  simpa only [nsmul_eq_mul, mul_one] using ZMod.natCast_zmod_val c.toAdd

variable
  (hcov : ∀ d, T * R d = scalar (lambda d) * R (act (fieldGenerator f) d) * T)
  (hlambda : ∀ d, lambda (act (fieldGenerator f) d)=lambda d)

include hcov hlambda in
theorem power_covariance (k : ℕ) (d : D) :
    T^k * R d = scalar (lambda d ^ k) * R (act (fieldGenerator f ^ k) d) * T^k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        T^(k+1) * R d = T * (T^k * R d) := by rw [pow_succ']; simp only [mul_assoc]
        _ = T * (scalar (lambda d ^ k) * R (act (fieldGenerator f ^ k) d) * T^k) := by rw [ih]
        _ = scalar (lambda d ^ k) * (T * R (act (fieldGenerator f ^ k) d)) * T^k := by
          simp only [← mul_assoc]
          rw [← (scalar_commute (lambda d ^ k) T).eq]
        _ = scalar (lambda d ^ k) *
            (scalar (lambda (act (fieldGenerator f ^ k) d)) *
              R (act (fieldGenerator f) (act (fieldGenerator f ^ k) d)) * T) * T^k := by rw [hcov]
        _ = scalar (lambda d ^ (k+1)) * R (act (fieldGenerator f ^ (k+1)) d) * T^(k+1) := by
          have hlam : lambda (act (fieldGenerator f ^ k) d) = lambda d := by
            clear ih
            induction k with
            | zero => simp
            | succ k ih =>
                rw [pow_succ', map_mul, MulAut.mul_apply, hlambda, ih]
          rw [hlam, pow_succ, map_mul]
          rw [pow_succ' (fieldGenerator f), map_mul, MulAut.mul_apply]
          rw [pow_succ' T]
          simp only [mul_assoc]

/-- Actual normal-form matrices on the original finite cyclic semidirect product. -/
def upperMatrix (a : D ⋊[act] Cf f) : (Matrix (Fin r) (Fin r) K)ˣ :=
  R a.left * T ^ a.right.toAdd.val

@[simp] theorem upperMatrix_one : upperMatrix f act R T 1 = 1 := by
  simp [upperMatrix]

@[simp] theorem upperMatrix_normal (d : D) :
    upperMatrix f act R T (SemidirectProduct.inl d)=R d := by
  simp [upperMatrix]

include hTf hcov hlambda in
theorem upperMatrix_mul (a b : D ⋊[act] Cf f) :
    upperMatrix f act R T a * upperMatrix f act R T b =
      scalar (lambda b.left ^ a.right.toAdd.val) * upperMatrix f act R T (a*b) := by
  have hcross := power_covariance f act R T lambda hcov hlambda a.right.toAdd.val b.left
  rw [generator_pow] at hcross
  have hpower : T^(a.right.toAdd.val+b.right.toAdd.val) = T^((a.right*b.right).toAdd.val) := by
    change T^(a.right.toAdd.val+b.right.toAdd.val) = T^((a.right.toAdd+b.right.toAdd).val)
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hTf]
  change (R a.left * T^a.right.toAdd.val) * (R b.left * T^b.right.toAdd.val) =
    scalar (lambda b.left ^ a.right.toAdd.val) *
      (R (a.left * act a.right b.left) * T^((a.right*b.right).toAdd.val))
  calc
    _ = R a.left * (T^a.right.toAdd.val * R b.left) * T^b.right.toAdd.val := by simp only [mul_assoc]
    _ = R a.left * (scalar (lambda b.left ^ a.right.toAdd.val) *
        R (act a.right b.left) * T^a.right.toAdd.val) * T^b.right.toAdd.val := by rw [hcross]
    _ = scalar (lambda b.left ^ a.right.toAdd.val) *
        (R a.left * R (act a.right b.left)) * (T^a.right.toAdd.val*T^b.right.toAdd.val) := by
      simp only [← mul_assoc]
      rw [(scalar_commute (lambda b.left ^ a.right.toAdd.val) (R a.left)).eq]
    _ = _ := by rw [← map_mul, ← pow_add, hpower]; simp only [mul_assoc]

#check generator_pow
#check power_covariance
#check upperMatrix
#check upperMatrix_one
#check upperMatrix_normal
#check upperMatrix_mul

end Feit.E7MixedUpperProjectiveR49
