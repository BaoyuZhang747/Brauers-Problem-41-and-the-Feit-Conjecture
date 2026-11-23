import Feit.ProjectiveMatrixDualityR2

/-! Applying a single quotient cochain to the actual upper matrices.
The inverse ratio identities produce the lower factor, lower coefficient
return and lower centralizer scalar, while the original normal matrices
remain unchanged. These are algebraic glue for the source construction. -/

noncomputable section
namespace Feit.ProjectivePairCorrectionR2
open ProjectiveMatrixDuality ProjectiveCochains

variable {A J K : Type*} [Group A] [Group J] [Field K]
  (q : A →* J) {r : ℕ}

def correct (k : J → Kˣ) (X : A → (Matrix (Fin r) (Fin r) K)ˣ) (a : A) :
    (Matrix (Fin r) (Fin r) K)ˣ := scalar (k (q a)) * X a

theorem correct_one (k : J → Kˣ) (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
    (hk : k 1 = 1) (hX : X 1 = 1) : correct q k X 1 = 1 := by
  simp only [correct, map_one, hk, hX, one_mul]

theorem correct_kernel (k : J → Kˣ) (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
    (hk : k 1 = 1) (a : A) (ha : q a = 1) : correct q k X a = X a := by
  simp only [correct, ha, hk, map_one, one_mul]

theorem correct_mul (k : J → Kˣ) (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
    (f g : J → J → Kˣ)
    (hX : ∀ a b, X a * X b = scalar (f (q a) (q b)) * X (a * b))
    (hk : ∀ a b, coboundary k a b = (f a b / g a b)⁻¹) (a b : A) :
    correct q k X a * correct q k X b = scalar (g (q a) (q b)) * correct q k X (a * b) := by
  have he := (div_eq_iff_eq_mul).mp (hk (q a) (q b))
  change k (q a) * k (q b) = (f (q a) (q b) / g (q a) (q b))⁻¹ * k (q a * q b) at he
  have hc : k (q a) * k (q b) * f (q a) (q b) = g (q a) (q b) * k (q (a * b)) := by
    rw [he, map_mul]
    calc
      _ = ((f (q a) (q b) / g (q a) (q b))⁻¹ * f (q a) (q b)) * k (q a * q b) := by ac_rfl
      _ = _ := by simp [div_eq_mul_inv]
  calc
    _ = scalar (k (q a)) * (X a * scalar (k (q b))) * X b := by
      simp only [correct, mul_assoc]
    _ = scalar (k (q a)) * (scalar (k (q b)) * X a) * X b := by
      rw [(scalar_commute (k (q b)) (X a)).eq]
    _ = scalar (k (q a) * k (q b)) * (X a * X b) := by
      rw [map_mul]
      simp only [mul_assoc]
    _ = scalar (k (q a) * k (q b) * f (q a) (q b)) * X (a * b) := by
      simp only [hX, map_mul, mul_assoc]
    _ = _ := by rw [hc, map_mul]; simp only [correct, mul_assoc]

theorem correct_return (k u v : J → Kˣ)
    (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
    (σ : K ≃+* K) (S : (Matrix (Fin r) (Fin r) K)ˣ)
    (hX : ∀ a, coefficient σ (X a) = scalar (u (q a)) * MulAut.conj S (X a))
    (hk : ∀ j, unitAction σ (k j) / k j = (u j / v j)⁻¹) (a : A) :
    coefficient σ (correct q k X a) = scalar (v (q a)) * MulAut.conj S (correct q k X a) := by
  have he := (div_eq_iff_eq_mul).mp (hk (q a))
  have hs : unitAction σ (k (q a)) * u (q a) = v (q a) * k (q a) := by
    rw [he]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  simp only [correct, map_mul, coefficient_scalar, hX, conj_scalar]
  rw [← mul_assoc, ← map_mul, hs, map_mul, mul_assoc]

theorem correct_scalar (k : J → Kˣ) (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
    (a : A) (e f : Kˣ) (hX : X a = scalar e) (hk : k (q a) = (e / f)⁻¹) :
    correct q k X a = scalar f := by
  rw [correct, hX, hk, ← map_mul]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

end Feit.ProjectivePairCorrectionR2
