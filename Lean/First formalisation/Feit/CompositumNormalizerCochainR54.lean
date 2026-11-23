import Feit.MatchedTensorFixedness
import Feit.ProjectiveDomainTwists

/-!
The new normalizer part of current red:compositum(iii).  The cochain is
derived from actual projective multiplication, for every ambient element;
there is no hypothesis that conjugation fixes the normal subgroup pointwise.
The original application restricts the same ambient factor to J and J ∩ U.
-/
namespace Feit.CompositumNormalizerCochainR54

open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners

variable {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι]

def conjugationCochain (f : G → G → Kˣ) (u x : G) : Kˣ :=
  f u u⁻¹ / (f u x * f (u * x) u⁻¹)

/-- The actual inner-conjugation matrix identity, with its forced scalar. -/
theorem projective_conjugation
    (f : G → G → Kˣ) (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun x => (P x : Matrix ι ι K)))
    (h1 : P 1 = 1) (u x : G) :
    (P (u * x * u⁻¹) : Matrix ι ι K) =
      (conjugationCochain f u x : K) •
        ((P u : Matrix ι ι K) * (P x : Matrix ι ι K) *
          (↑(P u)⁻¹ : Matrix ι ι K)) := by
  have hp : (P u : Matrix ι ι K) * (P u⁻¹ : Matrix ι ι K) =
      (f u u⁻¹ : K) • (1 : Matrix ι ι K) := by
    simpa only [mul_inv_cancel, h1, Units.val_one] using hP u u⁻¹
  have hi := congrArg (fun M : Matrix ι ι K => (↑(P u)⁻¹ : Matrix ι ι K) * M) hp
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hi
  let d : Kˣ := f u x * f (u * x) u⁻¹
  have hm : (d : K) • (P (u * x * u⁻¹) : Matrix ι ι K) =
      (f u u⁻¹ : K) •
        ((P u : Matrix ι ι K) * (P x : Matrix ι ι K) *
          (↑(P u)⁻¹ : Matrix ι ι K)) := by
    calc
      _ = ((P u : Matrix ι ι K) * (P x : Matrix ι ι K)) *
          (P u⁻¹ : Matrix ι ι K) := by
        rw [hP u x, Matrix.smul_mul, hP (u * x) u⁻¹, smul_smul]
        rfl
      _ = _ := by rw [hi, Matrix.mul_smul]
  have hm' := congrArg (fun M : Matrix ι ι K => ((d⁻¹ : Kˣ) : K) • M) hm
  have result : (P (u * x * u⁻¹) : Matrix ι ι K) =
      ((d⁻¹ * f u u⁻¹ : Kˣ) : K) •
        ((P u : Matrix ι ι K) * (P x : Matrix ι ι K) *
          (↑(P u)⁻¹ : Matrix ι ι K)) := by
    simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul] using hm'
  simpa only [conjugationCochain, d, div_eq_mul_inv, mul_comm] using result

/-- The conjugation cochain has the factor quotient forced by the same
invertible associated matrices. Nonempty dimension is used only for scalar
cancellation, through the retained scalar-change theorem. -/
theorem conjugation_coboundary [Nonempty ι]
    (f : G → G → Kˣ) (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun x => (P x : Matrix ι ι K)))
    (h1 : P 1 = 1) (u x y : G) :
    coboundary (conjugationCochain f u) x y =
      f (u * x * u⁻¹) (u * y * u⁻¹) / f x y := by
  let P0 : G → (Matrix ι ι K)ˣ := fun z => P u * P z * (P u)⁻¹
  have hP0 : HasMatrixFactor f (fun z => (P0 z : Matrix ι ι K)) := by
    intro v w
    change ((P u : Matrix ι ι K) * (P v : Matrix ι ι K) *
        (↑(P u)⁻¹ : Matrix ι ι K)) *
      ((P u : Matrix ι ι K) * (P w : Matrix ι ι K) *
        (↑(P u)⁻¹ : Matrix ι ι K)) =
      (f v w : K) • ((P u : Matrix ι ι K) * (P (v * w) : Matrix ι ι K) *
        (↑(P u)⁻¹ : Matrix ι ι K))
    calc
      _ = (P u : Matrix ι ι K) *
          ((P v : Matrix ι ι K) *
            ((↑(P u)⁻¹ : Matrix ι ι K) * (P u : Matrix ι ι K)) *
              (P w : Matrix ι ι K)) * (↑(P u)⁻¹ : Matrix ι ι K) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Units.inv_mul, Matrix.mul_one, hP v w,
          Matrix.mul_smul, Matrix.smul_mul]
  let a : G →* G := (MulAut.conj u).toMonoidHom
  have hc : ∀ z, (P (a z) : Matrix ι ι K) =
      (conjugationCochain f u z : K) • (P0 z : Matrix ι ι K) := by
    intro z
    exact projective_conjugation f P hP h1 u z
  apply Feit.ProjectiveDomainTwists.coboundary_of_scalar_change
    f (fun v w => f (a v) (a w)) (conjugationCochain f u) P0 hP0
  intro v w
  simpa only [hc] using
    Feit.ProjectiveTensor.matrixFactor_comap a f
      (fun z => (P z : Matrix ι ι K)) hP v w

/-- The actual mixed normalizer/Galois coefficient system has the original
inverse factor. The normalizer element is allowed outside H: only the explicit
embedding and compatibility with its domain automorphism are required. The
same ambient associated matrices and their actual coefficient-return
intertwiner determine every scalar; no cochain equation is an input. -/
theorem mixed_inverse_factor [Nonempty ι]
    {H κ : Type*} [Group H] [Fintype κ] [DecidableEq κ]
    (e : H →* G) (a : H →* H) (u : G)
    (ha : ∀ x, e (a x) = u * e x * u⁻¹)
    (f : G → G → Kˣ) (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun x => (P x : Matrix ι ι K)))
    (h1 : P 1 = 1) (σ : K ≃+* K) (b : H → Kˣ)
    (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ b (fun x => P (e x)) T)
    (B : H → Matrix κ κ K)
    (hB : HasMatrixFactor (fun x y => (f (e x) (e y))⁻¹) B) :
    HasMatrixFactor (fun x y => (f (e x) (e y))⁻¹)
      (fun x => (σ (conjugationCochain f u (e x) : K) * (b x : K)) •
        (B (a x)).map σ) := by
  let fH : H → H → Kˣ := fun x y => f (e x) (e y)
  let cH : H → Kˣ := fun x => conjugationCochain f u (e x)
  have hc : ∀ x y, coboundary cH x y = fH (a x) (a y) / fH x y := by
    intro x y
    simpa only [cH, coboundary, fH, map_mul, ha] using
      conjugation_coboundary f P hP h1 u (e x) (e y)
  have hBD : HasMatrixFactor (fun x y => (fH x y)⁻¹)
      (cochainTwist cH (fun x => B (a x))) :=
    Feit.ProjectiveDomainTwists.inverse_factor_of_coboundary
      fH (fun x y => fH (a x) (a y)) cH (fun x => B (a x))
      (Feit.ProjectiveTensor.matrixFactor_comap a _ B hB) hc
  have hm := inverse_factor_preserved_of_coefficient_return
    fH b σ (fun x => P (e x)) T
    (Feit.ProjectiveTensor.matrixFactor_comap e f
      (fun x => (P x : Matrix ι ι K)) hP) hT
    (cochainTwist cH (fun x => B (a x))) hBD
  have hmap : ∀ x, coefficientTwist σ
      (cochainTwist cH (fun z => B (a z))) x =
      σ (cH x : K) • (B (a x)).map σ := by
    intro x
    exact Matrix.map_smul' σ.toRingHom _ _ (map_mul σ.toRingHom)
  have hfunctions : cochainTwist b
      (coefficientTwist σ (cochainTwist cH (fun z => B (a z)))) =
      (fun x => (σ (cH x : K) * (b x : K)) • (B (a x)).map σ) := by
    funext x
    change (b x : K) • coefficientTwist σ
      (cochainTwist cH (fun z => B (a z))) x = _
    rw [hmap, smul_smul, mul_comm]
  rw [hfunctions] at hm
  exact hm

end Feit.CompositumNormalizerCochainR54
