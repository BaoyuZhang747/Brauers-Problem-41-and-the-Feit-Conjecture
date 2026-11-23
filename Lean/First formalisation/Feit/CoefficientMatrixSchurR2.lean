import Feit.ProjectiveNormalComparisonR2
import Feit.CoefficientCharacterEquivalence
import Feit.BrauerRealisation

/-! Actual coefficient matrices and Schur descent along a complex embedding. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ProjectiveMatrixDuality

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def mapUnits (φ : K →+* ℂ) : (Matrix ι ι K)ˣ →* (Matrix ι ι ℂ)ˣ :=
  Units.map φ.mapMatrix.toMonoidHom

@[simp] theorem mapUnits_coe (φ : K →+* ℂ) (A : (Matrix ι ι K)ˣ) :
    (mapUnits φ A : Matrix ι ι ℂ) = (A : Matrix ι ι K).map φ := rfl

theorem mapUnits_injective (φ : K →+* ℂ) : Function.Injective (mapUnits (ι := ι) φ) := by
  intro A B h
  apply Units.ext
  ext i j
  apply φ.injective
  exact congrArg (fun M : (Matrix ι ι ℂ)ˣ => (M : Matrix ι ι ℂ) i j) h

theorem mapUnits_scalar (φ : K →+* ℂ) (a : Kˣ) :
    mapUnits (ι := ι) φ (scalar a) = scalar (Units.map φ.toMonoidHom a) := by
  apply Units.ext
  ext i j
  by_cases hij : i = j <;> simp [mapUnits_coe, scalar_coe, hij]

theorem mapUnits_dual (φ : K →+* ℂ) (A : (Matrix ι ι K)ˣ) :
    mapUnits φ (dual A) = dual (mapUnits φ A) := by
  apply Units.ext
  simp only [mapUnits_coe, dual_coe, ← map_inv]
  rfl

theorem mapUnits_conj (φ : K →+* ℂ) (A B : (Matrix ι ι K)ˣ) :
    mapUnits φ (MulAut.conj A B) = MulAut.conj (mapUnits φ A) (mapUnits φ B) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

variable {H : Type*} [Group H]

def representationMatrixOver (ρ : Representation K H (ι → K)) :
    H →* (Matrix ι ι K)ˣ :=
  (Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom).comp ρ.asGroupHom

@[simp] theorem representationMatrixOver_coe (ρ : Representation K H (ι → K)) (h : H) :
    (representationMatrixOver ρ h : Matrix ι ι K) = LinearMap.toMatrixAlgEquiv' (ρ h) := rfl

theorem mapUnits_representation (φ : K →+* ℂ) (ρ : Representation K H (ι → K)) (h : H) :
    mapUnits φ (representationMatrixOver ρ h) =
      representationMatrix (coordinateScalarExtension φ ρ) h := by
  apply Units.ext
  exact (toMatrix_coordinateScalarExtension φ ρ h).symm

theorem representationMatrixOver_comp {J : Type*} [Group J]
    (ρ : Representation K H (ι → K)) (f : J →* H) (j : J) :
    representationMatrixOver (ρ.comp f) j = representationMatrixOver ρ (f j) := by
  apply Units.ext
  rfl

/-- Schur's complex scalar is an actual coefficient-field entry, so scalar
descent is proved rather than assumed. -/
theorem scalar_matrix_over_of_commutes [Nonempty ι]
    (φ : K →+* ℂ) (ρ : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (A : Matrix ι ι K)
    (hA : ∀ h, A * LinearMap.toMatrixAlgEquiv' (ρ h) =
      LinearMap.toMatrixAlgEquiv' (ρ h) * A) :
    ∃ a : K, A = a • 1 := by
  have hC : ∀ h, A.map φ * LinearMap.toMatrixAlgEquiv' ((coordinateScalarExtension φ ρ) h) =
      LinearMap.toMatrixAlgEquiv' ((coordinateScalarExtension φ ρ) h) * A.map φ := by
    intro h
    have hh := congrArg φ.mapMatrix (hA h)
    change A.map φ * (representationMatrix (coordinateScalarExtension φ ρ) h : Matrix ι ι ℂ) =
      (representationMatrix (coordinateScalarExtension φ ρ) h : Matrix ι ι ℂ) * A.map φ
    rw [← mapUnits_representation φ ρ h]
    simpa only [map_mul, RingHom.mapMatrix_apply, mapUnits_coe,
      representationMatrixOver_coe] using hh
  obtain ⟨a, ha⟩ := Feit.scalar_matrix_of_commutes (coordinateScalarExtension φ ρ) (A.map φ) hC
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hai : φ (A i i) = a := by
    simpa using congrArg (fun B : Matrix ι ι ℂ => B i i) ha
  refine ⟨A i i, ?_⟩
  ext r s
  apply φ.injective
  have hh := congrArg (fun B : Matrix ι ι ℂ => B r s) ha
  by_cases hrs : r = s
  · subst s
    simpa only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hai] using hh
  · simpa [Matrix.one_apply, hrs] using hh

/-- Two actual coefficient-field normal implementers differ by a scalar
in that same field, by absolute irreducibility. -/
theorem exists_scalar_over_of_conjugations_eq [Nonempty ι]
    (φ : K →+* ℂ) (ρ : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (A B : (Matrix ι ι K)ˣ)
    (h : ∀ n, MulAut.conj A (representationMatrixOver ρ n) =
      MulAut.conj B (representationMatrixOver ρ n)) :
    ∃ a : Kˣ, A = scalar a * B := by
  have hc : ∀ n, (B⁻¹ * A) * representationMatrixOver ρ n =
      representationMatrixOver ρ n * (B⁻¹ * A) := by
    intro n
    have hh := congrArg (fun z => B⁻¹ * z * A) (h n)
    simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one] using hh
  obtain ⟨a, ha⟩ := scalar_matrix_over_of_commutes φ ρ (B⁻¹ * A : (Matrix ι ι K)ˣ)
    (fun n => by simpa only [Units.val_mul, representationMatrixOver_coe]
      using congrArg Units.val (hc n))
  have ha0 : a ≠ 0 := by
    intro hzero
    exact (B⁻¹ * A).ne_zero (by simpa [hzero] using ha)
  have hu : B⁻¹ * A = scalar (ι := ι) (Units.mk0 a ha0) := by
    apply Units.ext
    simpa only [scalar_coe, Units.val_mk0] using ha
  refine ⟨Units.mk0 a ha0, ?_⟩
  rw [(scalar_commute (Units.mk0 a ha0) B).eq, ← hu]
  simp only [mul_inv_cancel_left]

theorem conjugations_eq_over_of_irreducible [Nonempty ι]
    (φ : K →+* ℂ) (ρ : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (A B : (Matrix ι ι K)ˣ)
    (h : ∀ n, MulAut.conj A (representationMatrixOver ρ n) =
      MulAut.conj B (representationMatrixOver ρ n))
    (M : (Matrix ι ι K)ˣ) : MulAut.conj A M = MulAut.conj B M := by
  obtain ⟨a, rfl⟩ := exists_scalar_over_of_conjugations_eq φ ρ A B h
  exact scalar_mul_conj a B M

end Feit.ProjectiveMatrixDuality
