import Feit.FieldPrimeCyclicTwelveMatricesR32
import Feit.FiniteFieldNormLine
import Feit.FiniteUnitaryFixedMatricesR3
import Feit.QuadraticFiniteFieldTraceOneR2

/-! Construct the order-twelve elements inside the precise SL3 and Gram-unitary
subgroups used in the prime-field subsystem argument. Only the actual injective
subsystem map into the original group is supplied; no order-twelve element is. -/
noncomputable section
namespace Feit.FieldPrimeCyclicTwelveSubsystemR32
open Matrix
open scoped MatrixGroups
open FieldPrimeCyclicTwelveMatricesR32

variable {k : Type*} [Field k]

def scalarThird (z : kˣ) (hz : z ^ 3 = 1) : SL(3, k) :=
  ⟨(z : k) • (1 : Matrix (Fin 3) (Fin 3) k), by
    have h : (z : k) ^ 3 = 1 := by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun w : kˣ => (w : k)) hz
    simpa [Matrix.det_smul] using h⟩

theorem scalarThird_cube (z : kˣ) (hz : z ^ 3 = 1) : scalarThird z hz ^ 3 = 1 := by
  apply Subtype.ext
  have h : (z : k) ^ 3 = 1 := by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun w : kˣ => (w : k)) hz
  change ((z : k) • (1 : Matrix (Fin 3) (Fin 3) k)) ^ 3 = 1
  simp [smul_pow, h]

theorem scalarThird_order (z : kˣ) (hz : orderOf z = 3) :
    orderOf (scalarThird z (hz ▸ pow_orderOf_eq_one z)) = 3 := by
  apply orderOf_eq_prime (scalarThird_cube _ _)
  intro h
  have he := congrArg (fun g : SL(3, k) => g 0 0) h
  have hv : (z : k) = 1 := by simpa [scalarThird] using he
  have hu : z = 1 := Units.ext hv
  simpa [hu] using hz

theorem scalarThird_commute (z : kˣ) (hz : z ^ 3 = 1) (g : SL(3, k)) :
    Commute (scalarThird z hz) g := by
  apply Subtype.ext
  change ((z : k) • (1 : Matrix (Fin 3) (Fin 3) k)) * (g : Matrix (Fin 3) (Fin 3) k) =
    (g : Matrix (Fin 3) (Fin 3) k) * ((z : k) • 1)
  simp [smul_mul_assoc, mul_smul_comm]

def unitarySL (sigma : k ≃+* k) (H : (Matrix (Fin 3) (Fin 3) k)ˣ) :
    Subgroup (SL(3, k)) :=
  (FiniteUnitaryFixedMatricesR3.unitaryGroup sigma H).comap SpecialLinearGroup.toGL

theorem mem_unitarySL (sigma : k ≃+* k) (H : (Matrix (Fin 3) (Fin 3) k)ˣ)
    (g : SL(3, k)) :
    g ∈ unitarySL sigma H ↔
      ((g : Matrix (Fin 3) (Fin 3) k).map sigma).transpose * H.val *
        (g : Matrix (Fin 3) (Fin 3) k) = H.val :=
  FiniteUnitaryFixedMatricesR3.mem_unitaryGroup sigma H (SpecialLinearGroup.toGL g)

theorem scalarThird_unitary (sigma : k ≃+* k) (H : (Matrix (Fin 3) (Fin 3) k)ˣ)
    (z : kˣ) (hz : z ^ 3 = 1) (hnorm : sigma (z : k) * (z : k) = 1) :
    scalarThird z hz ∈ unitarySL sigma H := by
  apply (mem_unitarySL _ _ _).mpr
  have hm : ((((z : k) • (1 : Matrix (Fin 3) (Fin 3) k)).map sigma).transpose) =
      sigma (z : k) • (1 : Matrix (Fin 3) (Fin 3) k) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [Matrix.one_apply, hij, Ne.symm hij]
  change (((z : k) • (1 : Matrix (Fin 3) (Fin 3) k)).map sigma).transpose *
    H.val * ((z : k) • 1) = H.val
  rw [hm]
  have hnorm' : (z : k) * sigma (z : k) = 1 := by rw [mul_comm, hnorm]
  simp [smul_mul_assoc, mul_smul_comm, smul_smul, hnorm, hnorm']

def antiGramUnit : (Matrix (Fin 3) (Fin 3) k)ˣ :=
  ⟨antiGram, antiGram, antiGram_square, antiGram_square⟩

theorem exists_order_twelve_sl3 [Finite k] (p : ℕ) (hcard : Nat.card k = p)
    (hmod : p % 3 = 1) (hodd : (2 : k) ≠ 0) :
    ∃ g : SL(3, k), orderOf g = 12 := by
  have hdiv : 3 ∣ Nat.card k - 1 := by
    rw [hcard]; apply Nat.dvd_of_mod_eq_zero; omega
  obtain ⟨z, hz⟩ := FiniteFieldNormLine.exists_unit_order k hdiv
  let a := scalarThird z (hz ▸ pow_orderOf_eq_one z)
  have ha : orderOf a = 3 := scalarThird_order z hz
  have hb : orderOf (blockQuarter : SL(3, k)) = 4 := blockQuarter_order hodd
  refine ⟨a * blockQuarter, ?_⟩
  rw [(scalarThird_commute z _ blockQuarter).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [ha, hb]; decide), ha, hb]

theorem unitary_pair_order (sigma : k ≃+* k) (H : (Matrix (Fin 3) (Fin 3) k)ˣ)
    (z : kˣ) (hz : orderOf z = 3) (hnorm : sigma (z : k) * (z : k) = 1)
    (u : SL(3, k)) (hu : orderOf u = 4) (hunitary : u ∈ unitarySL sigma H) :
    ∃ g : unitarySL sigma H, orderOf g = 12 := by
  let a : unitarySL sigma H :=
    ⟨scalarThird z (hz ▸ pow_orderOf_eq_one z), scalarThird_unitary sigma H z _ hnorm⟩
  let b : unitarySL sigma H := ⟨u, hunitary⟩
  have ha : orderOf a = 3 :=
    (orderOf_injective (unitarySL sigma H).subtype Subtype.val_injective a).symm.trans
      (scalarThird_order z hz)
  have hb : orderOf b = 4 :=
    (orderOf_injective (unitarySL sigma H).subtype Subtype.val_injective b).symm.trans hu
  have hc : Commute a b := Subtype.ext (scalarThird_commute z (hz ▸ pow_orderOf_eq_one z) u)
  refine ⟨a * b, ?_⟩
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide), ha, hb]

section Quadratic
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

theorem cubic_norm_one (p : ℕ) (hcard : Nat.card F = p) (hmod : p % 3 = 2)
    (z : Kˣ) (hz : orderOf z = 3) :
    QuadraticFiniteFieldTraceOneR2.sigma F K hquad (z : K) * (z : K) = 1 := by
  have hp : z ^ p = z ^ 2 := by rw [← pow_mod_orderOf z p, hz, hmod]
  have h3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  rw [QuadraticFiniteFieldTraceOneR2.sigma_apply, hcard]
  change ((z ^ p : Kˣ) : K) * (z : K) = 1
  rw [hp]
  have hunit : z ^ 2 * z = 1 := by simpa [pow_succ] using h3
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun w : Kˣ => (w : K)) hunit

theorem exists_order_twelve_unitary_odd (p : ℕ) (hcard : Nat.card F = p)
    (hmod : p % 3 = 2) (hodd : (2 : K) ≠ 0) :
    ∃ g : unitarySL (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv 1,
      orderOf g = 12 := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  have hmodq : (p ^ 2) % 3 = 1 := by rw [Nat.pow_mod, hmod]
  have hdiv : 3 ∣ Nat.card K - 1 := by
    rw [QuadraticFiniteFieldTraceOneR2.card_eq F K hquad, hcard]
    apply Nat.dvd_of_mod_eq_zero; omega
  obtain ⟨z, hz⟩ := FiniteFieldNormLine.exists_unit_order K hdiv
  apply unitary_pair_order (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
    (1 : (Matrix (Fin 3) (Fin 3) K)ˣ) z hz
    (cubic_norm_one F K hquad p hcard hmod z hz)
    blockQuarter (blockQuarter_order hodd)
  apply (mem_unitarySL _ _ _).mpr
  simpa only [Units.val_one, Matrix.mul_one] using
    blockQuarter_gram (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv

theorem exists_order_twelve_unitary_two [CharP K 2] (hcard : Nat.card F = 2) :
    ∃ g : unitarySL (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (antiGramUnit : (Matrix (Fin 3) (Fin 3) K)ˣ), orderOf g = 12 := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  have hdiv : 3 ∣ Nat.card K - 1 := by
    rw [QuadraticFiniteFieldTraceOneR2.card_eq F K hquad, hcard]; decide
  obtain ⟨z, hz⟩ := FiniteFieldNormLine.exists_unit_order K hdiv
  let c := QuadraticFiniteFieldTraceOneR2.delta F K hquad
  apply unitary_pair_order _ _ z hz (cubic_norm_one F K hquad 2 hcard (by decide) z hz)
    (charTwoUnipotent c) (charTwo_order c)
  apply (mem_unitarySL _ _ _).mpr
  exact charTwo_gram _ c (QuadraticFiniteFieldTraceOneR2.delta_add_sigma F K hquad)

end Quadratic

theorem injective_subsystem_order_twelve {H G : Type*} [Group H] [Group G]
    (e : H →* G) (he : Function.Injective e) (h : ∃ x : H, orderOf x = 12) :
    ∃ x : G, orderOf x = 12 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨e x, (orderOf_injective e he x).trans hx⟩

end Feit.FieldPrimeCyclicTwelveSubsystemR32
