import Feit.EvenC2PrincipalPhaseR40
import Feit.CyclicAutomorphismAmbient
import Mathlib.Algebra.Group.End

/-! The literal even-C2 cuspidal rotation and its scalar normalization.
The cohomological eigenspace and functorial pullback are original structural
attachments. The same local operator is retained over its coefficient field;
no global rational matrix, normalized period, quotient line or return is input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.EvenC2CuspidalPhaseR40
open ModularCyclicExtension (scalarUnit)
open EvenC2PrincipalPhaseR40

/-- The actual pair rotation has the asserted square and full power. -/
theorem pair_rotation_powers {X : Type*} (tau F : Function.End X) (f : ℕ)
    (hcomm : Commute tau F) (hF : tau ^ (2*f) = F) :
    let T : Function.End (X × X) := fun x => (tau x.2, F (tau x.1))
    T^2 = (fun x => (F (tau (tau x.1)), F (tau (tau x.2)))) ∧
    T^(2*f) = (fun x => ((F^(f+1)) x.1, (F^(f+1)) x.2)) := by
  let T : Function.End (X × X) := fun x => (tau x.2, F (tau x.1))
  let D : Function.End X →* Function.End (X × X) :=
    { toFun := fun g x => (g x.1, g x.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hs : T^2 = D (F*tau^2) := by
    funext x
    apply Prod.ext
    · change tau (F (tau x.1)) = F (tau (tau x.1))
      exact congrFun hcomm.eq (tau x.1)
    · rfl
  refine ⟨hs, ?_⟩
  change T^(2*f) = D (F^(f+1))
  calc
    T^(2*f) = (T^2)^f := pow_mul T 2 f
    _ = (D (F*tau^2))^f := by rw [hs]
    _ = D ((F*tau^2)^f) := (map_pow D _ f).symm
    _ = D (F^f*(tau^2)^f) := by rw [(hcomm.symm.pow_right 2).mul_pow]
    _ = D (F^f*F) := by rw [← pow_mul, hF]
    _ = D (F^(f+1)) := by rw [pow_succ]

/-- Functorial powers and the actual Frobenius eigenvalue give A's defect. -/
theorem inverse_operator_defect {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (T F : (Module.End K V)ˣ)
    (u : Kˣ) (f : ℕ) (hT : T^(2*f) = F^(f+1))
    (hF : F = scalarUnit u) :
    (T⁻¹)^(2*f) = scalarUnit ((u^(f+1))⁻¹) := by
  rw [inv_pow, hT, hF, ← map_pow, ← map_inv]

/-- A literal cyclotomic root supplies alpha, including all positive f. -/
theorem exists_cuspidal_alpha (f : ℕ) [NeZero f] :
    ∃ alpha : cyclotomicClosureˣ,
      (alpha : cyclotomicClosure)^(2*f) = (-1)^(f+1) ∧
      (alpha : cyclotomicClosure)^(4*f) = 1 := by
  let z := CanonicalCyclicExtension.primitiveRoot (4*f)
  have hz0 : z ≠ 0 :=
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (4*f)).ne_zero (NeZero.ne _)
  let alpha : cyclotomicClosureˣ := Units.mk0 (z^(f+1)) (pow_ne_zero _ hz0)
  have hz : z^f = CanonicalCyclicExtension.primitiveRoot 4 :=
    CanonicalCyclicExtension.primitiveRoot_mul_pow_right 4 f
  refine ⟨alpha, ?_, ?_⟩
  · change (z^(f+1))^(2*f) = (-1)^(f+1)
    calc
      _ = (z^f)^(2*(f+1)) := by
        rw [← pow_mul, ← pow_mul]
        congr 1 <;> ring
      _ = ((CanonicalCyclicExtension.primitiveRoot 4)^2)^(f+1) := by
        rw [hz, pow_mul]
      _ = (-1)^(f+1) := by rw [literal_root_coordinates.2.1]
  · change (z^(f+1))^(4*f) = 1
    rw [pow_right_comm]
    change (CanonicalCyclicExtension.primitiveRoot (4*f)^(4*f))^(f+1) = 1
    rw [(CanonicalCyclicExtension.primitiveRoot_isPrimitive (4*f)).pow_eq_one, one_pow]

section Phase
variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- The same alpha gives both the normalizing power and the Q(i) phase power. -/
theorem cuspidal_phase_powers (f : ℕ) (i : Ω) (hi : i^2 = -1)
    (zeta alpha : Ωˣ) (hz : (zeta : Ω)^2 = i)
    (ha : (alpha : Ω)^(2*f) = (-1)^(f+1)) :
    ((alpha * normalizingPhase i hi zeta f : Ωˣ) : Ω)^(2*f) =
        (-(2 : Ω)^f)^(f+1) ∧
    ((alpha : Ω)*(zeta : Ω)^(f+1))^(2*f) = i^((f+1)*(f+2)) := by
  have hp : (2*(2 : Ω)^f)^f = ((2 : Ω)^f)^(f+1) := by
    rw [← pow_succ', ← pow_mul, ← pow_mul, Nat.mul_comm (f+1) f]
  constructor
  · rw [Units.val_mul, mul_pow, ha, (phase_powers i hi zeta hz f).1, hp]; exact (neg_pow ((2 : Ω)^f) (f+1)).symm
  · rw [mul_pow, ha, (phase_powers i hi zeta hz f).2,
      ← hi, ← pow_mul, ← pow_add]
    congr 1 <;> ring

/-- Fixing i leaves exactly the ratio of the full prescribed cuspidal phase. -/
theorem cuspidal_phase_ratio (f : ℕ) (i : Ω) (hi : i^2 = -1)
    (zeta alpha : Ωˣ) (sigma : Ω ≃+* Ω) (hfix : sigma i = i) :
    sigma ((alpha * normalizingPhase i hi zeta f : Ωˣ) : Ω) /
        ((alpha * normalizingPhase i hi zeta f : Ωˣ) : Ω) =
      sigma ((alpha : Ω)*(zeta : Ω)^(f+1)) /
        ((alpha : Ω)*(zeta : Ω)^(f+1)) := by
  simp only [Units.val_mul, map_mul, mul_div_mul_comm]
  rw [phase_ratio i hi zeta f sigma hfix]
end Phase

section LocalNormalization
variable {K Ω V : Type*} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
  [Algebra K Ω] [AddCommGroup V] [Module K V]

/-- The original local coefficient-field operator has normalized period 2f. -/
theorem normalized_local_period (f : ℕ) (i : Ω) (hi : i^2 = -1)
    (zeta alpha : Ωˣ) (hz : (zeta : Ω)^2 = i)
    (ha : (alpha : Ω)^(2*f) = (-1)^(f+1))
    (T F : (Module.End K V)ˣ) (u : Kˣ) (hu : (u : K) = -(2 : K)^f)
    (hT : T^(2*f) = F^(f+1)) (hF : F = scalarUnit u) :
    ScalarNormalizedBaseChangeR29.normalized
      (alpha * normalizingPhase i hi zeta f) T⁻¹ ^ (2*f) = 1 := by
  apply ScalarNormalizedBaseChangeR29.normalized_period
    (alpha * normalizingPhase i hi zeta f) T⁻¹ (u^(f+1)) (2*f)
  · exact inverse_operator_defect T F u f hT hF
  · apply Units.ext
    change ((alpha * normalizingPhase i hi zeta f : Ωˣ) : Ω)^(2*f) =
      algebraMap K Ω ((u : K)^(f+1))
    rw [(cuspidal_phase_powers f i hi zeta alpha hz ha).1, hu]
    simp only [map_pow, map_neg, map_ofNat]

/-- The full cuspidal phase constructs the actual quotient line and response. -/
theorem exists_local_quotient_return {G : Type*} [Group G]
    (phi : MulAut G) (f : ℕ) (horder : orderOf phi = 2*f)
    (i : Ω) (hi : i^2 = -1) (zeta alpha : Ωˣ)
    (hz : (zeta : Ω)^2 = i) (ha : (alpha : Ω)^(2*f) = (-1)^(f+1))
    (sigma : Ω ≃ₐ[K] Ω) (hfix : sigma i = i) (A : (Module.End K V)ˣ) :
    ∃ nu : CyclicAutomorphismAmbient.Ambient phi ⧸
        CyclicAutomorphismAmbient.normal phi →* Ωˣ,
      (nu (CyclicAutomorphismAmbient.generator phi) : Ω) =
        sigma ((alpha : Ω)*(zeta : Ω)^(f+1)) /
          ((alpha : Ω)*(zeta : Ω)^(f+1)) ∧
      ∀ x : Ω ⊗[K] V,
        ScalarNormalizedBaseChangeR29.coefficientEquiv sigma
          ((ScalarNormalizedBaseChangeR29.normalized
            (alpha * normalizingPhase i hi zeta f) A).val x) =
        (nu (CyclicAutomorphismAmbient.generator phi) : Ω) •
          (ScalarNormalizedBaseChangeR29.normalized
            (alpha * normalizingPhase i hi zeta f) A).val
              (ScalarNormalizedBaseChangeR29.coefficientEquiv sigma x) := by
  let a : Ωˣ := alpha*zeta^(f+1)
  let r : Ωˣ := Units.map sigma.toMonoidHom a / a
  have hr : (r : Ω) = sigma ((alpha : Ω)*(zeta : Ω)^(f+1)) /
      ((alpha : Ω)*(zeta : Ω)^(f+1)) := by
    simp only [r, a, Units.val_div_eq_div_val, Units.coe_map,
      Units.val_mul, Units.val_pow_eq_pow_val] <;> rfl
  have hp : r^(2*f) = 1 := by
    apply Units.ext
    change (r : Ω)^(2*f) = 1
    rw [hr, div_pow, ← map_pow, (cuspidal_phase_powers f i hi zeta alpha hz ha).2,
      map_pow, hfix]
    have hi0 : i ≠ 0 := by
      rw [← hz]
      exact pow_ne_zero _ zeta.ne_zero
    exact div_self (pow_ne_zero _ hi0)
  have hdvd : orderOf r ∣ orderOf (CyclicAutomorphismAmbient.generator phi) := by
    rw [CyclicAutomorphismAmbient.generator_order, horder]
    exact orderOf_dvd_of_pow_eq_one hp
  let nu := monoidHomOfForallMemZpowers
    (CyclicAutomorphismAmbient.generator_spans phi) (g' := r) hdvd
  have hnu : nu (CyclicAutomorphismAmbient.generator phi) = r :=
    monoidHomOfForallMemZpowers_apply_gen _ _
  refine ⟨nu, ?_, ?_⟩
  · rw [hnu]; exact hr
  · intro x
    rw [ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized, hnu, hr]
    exact congrArg (fun z : Ω => z •
      (ScalarNormalizedBaseChangeR29.normalized
        (alpha * normalizingPhase i hi zeta f) A).val
          (ScalarNormalizedBaseChangeR29.coefficientEquiv sigma x))
      (cuspidal_phase_ratio f i hi zeta alpha sigma.toRingEquiv hfix)
end LocalNormalization
end Feit.EvenC2CuspidalPhaseR40
