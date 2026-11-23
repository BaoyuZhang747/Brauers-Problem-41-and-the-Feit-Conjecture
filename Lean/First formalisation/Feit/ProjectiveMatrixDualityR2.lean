import Feit.ProjectiveDomainTwists
import Feit.SchurScalar

/-!
# Actual inverse-transpose operators and duality factors

The matrix calculations in `red:odd-multiplicity-duality`, round08
`parts/duality_return.tex`, lines 42--53 and 102--108. The cochain factor
and fixed-scalar square are conclusions of literal matrix equations.
No order-two condition on the domain automorphism is used.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

open ProjectiveCochains ProjectiveIntertwiners

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Scalar multiplication as an actual matrix unit. -/
def scalar : Kˣ →* (Matrix ι ι K)ˣ :=
  Units.map (algebraMap K (Matrix ι ι K)).toMonoidHom

@[simp] theorem scalar_coe (a : Kˣ) :
    (scalar (ι := ι) a : Matrix ι ι K) = (a : K) • 1 := by
  exact Algebra.algebraMap_eq_smul_one _

theorem scalar_commute (a : Kˣ) (M : (Matrix ι ι K)ˣ) :
    Commute (scalar a) M := by
  apply Units.ext
  simp [scalar_coe]

theorem scalar_injective [Nonempty ι] :
    Function.Injective (scalar (K := K) (ι := ι)) := by
  intro a b h
  apply Units.ext
  apply scalar_eq_of_smul_unit_eq (1 : (Matrix ι ι K)ˣ)
  simpa only [scalar_coe, Units.val_one] using congrArg Units.val h

/-- The contragredient on invertible matrices, with literal inverse transpose. -/
def dual : (Matrix ι ι K)ˣ →* (Matrix ι ι K)ˣ where
  toFun M :=
    ⟨(↑M⁻¹ : Matrix ι ι K).transpose, (M : Matrix ι ι K).transpose,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' M L := by
    apply Units.ext
    simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

@[simp] theorem dual_coe (M : (Matrix ι ι K)ˣ) :
    (dual M : Matrix ι ι K) = (↑M⁻¹ : Matrix ι ι K).transpose := rfl

@[simp] theorem dual_dual (M : (Matrix ι ι K)ˣ) : dual (dual M) = M := by
  apply Units.ext
  exact Matrix.transpose_transpose _

@[simp] theorem dual_scalar (a : Kˣ) :
    dual (scalar (ι := ι) a) = scalar a⁻¹ := by
  apply Units.ext
  change ((scalar (ι := ι) a)⁻¹ : (Matrix ι ι K)ˣ).val.transpose = _
  rw [← map_inv, scalar_coe, Matrix.transpose_smul, Matrix.transpose_one]

/-- Entrywise field automorphism on actual matrix units. -/
def coefficient (σ : K ≃+* K) : (Matrix ι ι K)ˣ →* (Matrix ι ι K)ˣ :=
  Units.map σ.toRingHom.mapMatrix.toMonoidHom

@[simp] theorem coefficient_coe (σ : K ≃+* K) (M : (Matrix ι ι K)ˣ) :
    (coefficient σ M : Matrix ι ι K) = (M : Matrix ι ι K).map σ := rfl

@[simp] theorem coefficient_scalar (σ : K ≃+* K) (a : Kˣ) :
    coefficient σ (scalar (ι := ι) a) = scalar (unitAction σ a) := by
  apply Units.ext
  simp only [coefficient_coe, scalar_coe, coe_unitAction]
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem coefficient_dual (σ : K ≃+* K) (M : (Matrix ι ι K)ˣ) :
    coefficient σ (dual M) = dual (coefficient σ M) := by
  apply Units.ext
  simp only [coefficient_coe, dual_coe, ← map_inv]
  rfl

@[simp] theorem conj_scalar (T : (Matrix ι ι K)ˣ) (a : Kˣ) :
    MulAut.conj T (scalar a) = scalar a := by
  change T * scalar a * T⁻¹ = scalar a
  rw [← (scalar_commute a T).eq]
  simp [mul_assoc]

theorem scalar_mul_conj (a : Kˣ) (T M : (Matrix ι ι K)ˣ) :
    MulAut.conj (scalar a * T) M = MulAut.conj T M := by
  change (scalar a * T) * M * (scalar a * T)⁻¹ = _
  rw [mul_inv_rev]
  change scalar a * T * M * (T⁻¹ * (scalar a)⁻¹) = _
  rw [← mul_assoc, mul_assoc (scalar a) T M,
    mul_assoc (scalar a) (T * M) T⁻¹]
  rw [(scalar_commute a (T * M * T⁻¹)).eq]
  simp [mul_assoc]

theorem matrixFactor_dual {G : Type*} [Monoid G]
    (f : G → G → Kˣ) (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K))) :
    HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (dual (P g) : Matrix ι ι K)) := by
  intro g h
  have hu : P g * P h = scalar (f g h) * P (g * h) := by
    apply Units.ext
    simpa using hP g h
  have hd := congrArg dual hu
  rw [map_mul dual, map_mul dual] at hd
  rw [dual_scalar] at hd
  simpa only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul] using
    congrArg Units.val hd

theorem matrixFactor_conj {G : Type*} [Monoid G]
    (f : G → G → Kˣ) (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (T : (Matrix ι ι K)ˣ) :
    HasMatrixFactor f (fun g => (MulAut.conj T (P g) : Matrix ι ι K)) := by
  intro g h
  have hu : P g * P h = scalar (f g h) * P (g * h) := by
    apply Units.ext
    simpa using hP g h
  have hd := congrArg (MulAut.conj T) hu
  rw [map_mul (MulAut.conj T), map_mul (MulAut.conj T)] at hd
  rw [conj_scalar] at hd
  simpa only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul] using
    congrArg Units.val hd

/-- Comparing the two actual factors forces the square coboundary. -/
theorem coboundary_of_duality [Nonempty ι] {G J : Type*} [Group G] [Group J]
    (π : G →* J) (hπ : Function.Surjective π) (d : MulAut G)
    (hd : ∀ g, π (d g) = π g) (α : J → J → Kˣ)
    (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor (fun g h => α (π g) (π h))
      (fun g => (P g : Matrix ι ι K)))
    (c : J → Kˣ) (T : (Matrix ι ι K)ˣ)
    (hT : ∀ g, P (d g) = scalar (c (π g)) * MulAut.conj T (dual (P g)))
    (q r : J) : coboundary c q r = α q r ^ 2 := by
  obtain ⟨g, rfl⟩ := hπ q
  obtain ⟨h, rfl⟩ := hπ r
  have hc := ProjectiveDomainTwists.coboundary_of_scalar_change
    (fun g h => (α (π g) (π h))⁻¹) (fun g h => α (π g) (π h))
    (fun g => c (π g)) (fun g => MulAut.conj T (dual (P g)))
    (matrixFactor_conj _ _ (matrixFactor_dual _ P hP) T)
    (by
      intro a b
      have he := hP (d a) (d b)
      dsimp only at he
      rw [← map_mul d, hd, hd, hT, hT, hT] at he
      simpa using he) g h
  simpa [coboundary, map_mul, div_eq_mul_inv, pow_two] using hc

/-- The entire fixed scalar locus obeys the square identity. -/
theorem cochain_at_fixed_scalar [Nonempty ι] {G J : Type*} [Group G] [Group J]
    (π : G →* J) (d : MulAut G) (P : G → (Matrix ι ι K)ˣ)
    (c : J → Kˣ) (T : (Matrix ι ι K)ˣ)
    (hT : ∀ g, P (d g) = scalar (c (π g)) * MulAut.conj T (dual (P g)))
    (g : G) (hg : d g = g) (e : Kˣ) (he : P g = scalar e) :
    c (π g) = e ^ 2 := by
  have h := hT g
  rw [hg, he, dual_scalar, conj_scalar, ← map_mul] at h
  have hh := scalar_injective h
  calc
    c (π g) = (c (π g) * e⁻¹) * e := by simp
    _ = e * e := by rw [← hh]
    _ = e ^ 2 := (pow_two e).symm

end Feit.ProjectiveMatrixDuality
