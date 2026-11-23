import Feit.MatrixCocycleCoverR2

/-!
# Actual return characters on the common central cover

The common projective return is only a function on the original quotient.
Its product with the Galois action on the central scalar is proved to be a
linear character of the cover quotient, using the actual matrix equations.
Thus no multiplicativity or final matched-pair return is supplied as input.
-/

noncomputable section
namespace Feit.CocycleCoverReturnsR2
open CentralCocycleExtension ProjectiveMatrixDuality ProjectiveCochains
open MatrixCocycleCoverR2 ProjectiveIntertwiners

section Hom
variable {G K : Type*} [Group G] [Field K] {r : ℕ} [Nonempty (Fin r)]

/-- A scalar-valued function detected by a genuine representation is multiplicative. -/
def scalarCharacter (R : G →* (Matrix (Fin r) (Fin r) K)ˣ)
    (e : G → Kˣ) (he : ∀ g, R g = scalar (e g)) : G →* Kˣ where
  toFun := e
  map_one' := scalar_injective (by rw [← he, map_one, map_one])
  map_mul' a b := scalar_injective (by rw [← he, map_mul, he, he, map_mul])

/-- Actual ordinary matrix returns force the scalar return to be a homomorphism. -/
def coefficientReturnHom (R : G →* (Matrix (Fin r) (Fin r) K)ˣ)
    (σ : K ≃+* K) (b : G → Kˣ) (U : (Matrix (Fin r) (Fin r) K)ˣ)
    (hU : ∀ g, U * coefficient σ (R g) = scalar (b g) * R g * U) : G →* Kˣ := by
  have hfactor : HasMatrixFactor (fun _ _ : G => (1 : Kˣ)) (fun g => (R g).val) := by
    intro a b
    simp only [map_mul, Units.val_mul, Units.val_one, one_smul]
  have hret : HasCoefficientReturn σ b R U := by
    intro g
    simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul]
      using congrArg Units.val (hU g)
  have hb (a b' : G) : b a * b b' / b (a * b') = 1 := by
    simpa only [coboundary, map_one, one_div_one] using
      coboundary_eq_of_coefficient_return (fun _ _ : G => (1 : Kˣ)) b σ R U hfactor hret a b'
  exact { toFun := b
          map_one' := by simpa using hb 1 1
          map_mul' := fun a b' => (div_eq_one.mp (hb a b')).symm }

end Hom

variable {A Z K : Type*} [Group A] [CommGroup Z] [Field K]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* Kˣ)

def returnValue (σ : K ≃+* K) (v : A ⧸ N → Kˣ) (x : Extension N α) : Kˣ :=
  unitAction σ (ι x.scalar) / ι x.scalar * v (QuotientGroup.mk' N x.base)

private theorem lift_return {r : ℕ} (σ : K ≃+* K)
    (v z : Kˣ) (P U : (Matrix (Fin r) (Fin r) K)ˣ)
    (h : U * coefficient σ P = scalar v * P * U) :
    U * coefficient σ (scalar z * P) =
      scalar (unitAction σ z / z * v) * (scalar z * P) * U := by
  rw [map_mul, coefficient_scalar]
  calc
    U * (scalar (unitAction σ z) * coefficient σ P) =
        scalar (unitAction σ z) * (U * coefficient σ P) := by
      rw [← mul_assoc, (scalar_commute (unitAction σ z) U).eq.symm, mul_assoc]
    _ = scalar (unitAction σ z * v) * P * U := by
      rw [h, map_mul]
      simp only [mul_assoc]
    _ = _ := by
      have hv : unitAction σ z * v = (unitAction σ z / z * v) * z := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm]
      rw [hv, map_mul]
      simp only [mul_assoc]

section Upper
variable {r : ℕ} (P : A → (Matrix (Fin r) (Fin r) K)ˣ)
  (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (σ : K ≃+* K) (v : A ⧸ N → Kˣ) (U : (Matrix (Fin r) (Fin r) K)ˣ)
  (hU : ∀ a, U * coefficient σ (P a) = scalar (v (QuotientGroup.mk' N a)) * P a * U)

include hU in
theorem upper_return (x : Extension N α) :
    U * coefficient σ (upperUnits N α ι P hP1 hPmul x) =
      scalar (returnValue N α ι σ v x) * upperUnits N α ι P hP1 hPmul x * U :=
  lift_return σ (v (QuotientGroup.mk' N x.base)) (ι x.scalar) (P x.base) U (hU x.base)

variable [Nonempty (Fin r)]

def returnCharacter : (Extension N α ⧸ normal N α) →* Kˣ :=
  QuotientGroup.lift (normal N α)
    (coefficientReturnHom (upperUnits N α ι P hP1 hPmul) σ (returnValue N α ι σ v) U
      (upper_return N α ι P hP1 hPmul σ v U hU)) (by
        rintro x ⟨n, rfl⟩
        change returnValue N α ι σ v (normalInclusion N α n) = 1
        have he := (coefficientReturnHom (upperUnits N α ι P hP1 hPmul) σ
          (returnValue N α ι σ v) U (upper_return N α ι P hP1 hPmul σ v U hU)).map_one
        change returnValue N α ι σ v 1 = 1 at he
        have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
        simpa only [returnValue, normalInclusion_scalar,
          normalInclusion_base, one_scalar, one_base, map_one, hn, one_div_one, one_mul] using he)

@[simp] theorem returnCharacter_mk (x : Extension N α) :
    returnCharacter N α ι P hP1 hPmul σ v U hU (QuotientGroup.mk' (normal N α) x) =
      returnValue N α ι σ v x := rfl

end Upper

section Lower
variable (H : Subgroup A) {s : ℕ} (Q : H → (Matrix (Fin s) (Fin s) K)ˣ)
  (hQ1 : Q 1 = 1)
  (hQmul : ∀ a b : H, Q a * Q b = scalar
    (ι (α (QuotientGroup.mk' N a.val) (QuotientGroup.mk' N b.val))) * Q (a * b))
  (σ : K ≃+* K) (v : A ⧸ N → Kˣ) (V : (Matrix (Fin s) (Fin s) K)ˣ)
  (hV : ∀ a : H, V * coefficient σ (Q a) =
    scalar (v (QuotientGroup.mk' N a.val)) * Q a * V)

include hV in
theorem lower_return (x : lower N α H) :
    V * coefficient σ (lowerUnits N α ι H Q hQ1 hQmul x) =
      scalar (returnValue N α ι σ v x.val) * lowerUnits N α ι H Q hQ1 hQmul x * V :=
  lift_return σ (v (QuotientGroup.mk' N x.val.base)) (ι x.val.scalar)
    (Q (lowerProjection N α H x)) V (hV (lowerProjection N α H x))

end Lower
end Feit.CocycleCoverReturnsR2
