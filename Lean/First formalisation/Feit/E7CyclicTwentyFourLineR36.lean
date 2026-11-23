import Feit.CyclicCarrierValueField
import Feit.CyclicComplexPairingR3
import Feit.CyclotomicStandardRoots

/-! The literal character and six elements of lit:e7-cyclotomic-subgroup.
The prescribed values are retained: lambda(z)=zeta3, lambda(u)=zeta8,
and lambda(z*u)=zeta24^11. The original prime-field embedding is separate.
No faithful character, cyclotomic field equality, or phase value is an input. -/
noncomputable section
namespace Feit.E7CyclicTwentyFourLineR36
open CyclicComplexPairingR3 CyclicCarrierValueField

def phase : Fin 6 → ℂ :=
  ![1, -1, (complexRoot 3 : ℂ), (complexRoot 3 : ℂ) ^ 2, Complex.I, -Complex.I]

def selectedElement {G : Type*} [Group G] (z u : G) : Fin 6 → G :=
  ![1, u ^ 4, z, z ^ 2, u ^ 2, (u ^ 2)⁻¹]

private theorem root_product :
    complexRoot 3 * complexRoot 8 = complexRoot 24 ^ 11 := by
  have h3 : complexRoot 24 ^ 8 = complexRoot 3 := by
    apply Units.ext
    exact congrArg (fun t : cyclotomicClosure => (t : ℂ))
      (CanonicalCyclicExtension.primitiveRoot_mul_pow_right 3 8)
  have h8 : complexRoot 24 ^ 3 = complexRoot 8 := by
    apply Units.ext
    exact congrArg (fun t : cyclotomicClosure => (t : ℂ))
      (CanonicalCyclicExtension.primitiveRoot_mul_pow_left 3 8)
  rw [← h3, ← h8, ← pow_add]

private theorem root_eight_square : (complexRoot 8 : ℂ) ^ 2 = Complex.I := by
  change Complex.exp (2 * Real.pi * Complex.I / 8) ^ 2 = Complex.I
  rw [← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℂ) * (2 * Real.pi * Complex.I / 8) =
    Real.pi / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

private theorem root_eight_fourth : (complexRoot 8 : ℂ) ^ 4 = -1 := by
  have hp : IsPrimitiveRoot (complexRoot 8 : ℂ) 8 :=
    IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 8 (by decide))
  exact (IsPrimitiveRoot.pow (by decide : 0 < 8) hp
    (by decide : 8 = 4 * 2)).eq_neg_one_of_two_right

/-- The six original Frobenius phases are literal twenty-fourth roots. -/
theorem phase_pow (i : Fin 6) : phase i ^ 24 = 1 := by
  have h3 : (complexRoot 3 : ℂ) ^ 3 = 1 := by
    exact (IsPrimitiveRoot.coe_units_iff.mpr
      (complexRoot_primitive 3 (by decide))).pow_eq_one
  fin_cases i
  · simp [phase]
  · norm_num [phase]
  · change (complexRoot 3 : ℂ) ^ 24 = 1
    rw [show 24 = 3 * 8 from rfl, pow_mul, h3, one_pow]
  · change ((complexRoot 3 : ℂ) ^ 2) ^ 24 = 1
    rw [← pow_mul, show 2 * 24 = 3 * 16 from rfl, pow_mul, h3, one_pow]
  · change Complex.I ^ 24 = 1
    rw [show 24 = 2 * 12 from rfl, pow_mul, Complex.I_sq]
    norm_num
  · change (-Complex.I) ^ 24 = 1
    rw [show 24 = 2 * 12 from rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num

/-- The actual cyclic subgroup has the prescribed faithful line. The table
uses the same z and u, including u^(-2), rather than an arbitrary preimage. -/
theorem exists_prescribed_line {G : Type*} [Group G] (z u : G)
    (hz : orderOf z = 3) (hu : orderOf u = 8) (hcomm : Commute z u) :
    Nat.card (Subgroup.zpowers (z * u)) = 24 ∧
    ∃ Z U : Subgroup.zpowers (z * u), (Z : G) = z ∧ (U : G) = u ∧
    ∃ lambda : Subgroup.zpowers (z * u) →* ℂˣ,
      Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 24 ∧
      lambda Z = complexRoot 3 ∧ lambda U = complexRoot 8 ∧
      lambda (Z * U) = complexRoot 24 ^ 11 ∧
      ∀ i : Fin 6, (lambda (selectedElement Z U i) : ℂ) = phase i := by
  have hzu : orderOf (z * u) = 24 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz, hu]; decide), hz, hu]
  have hz16 : (z * u) ^ 16 = z := by
    rw [hcomm.mul_pow, ← pow_mod_orderOf z 16, ← pow_mod_orderOf u 16, hz, hu]
    simp
  have hu9 : (z * u) ^ 9 = u := by
    rw [hcomm.mul_pow, ← pow_mod_orderOf z 9, ← pow_mod_orderOf u 9, hz, hu]
    simp
  let L0 := Subgroup.zpowers (z * u)
  let g : L0 := ⟨z * u, Subgroup.mem_zpowers _⟩
  have hg : ∀ l : L0, l ∈ Subgroup.zpowers g := by
    intro l
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp l.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  have hgo : orderOf g = 24 := (Subgroup.orderOf_coe g).symm.trans hzu
  let theta := complexRoot 3 * complexRoot 8
  have htheta : orderOf theta = 24 := by
    have hc : Commute (complexRoot 3) (complexRoot 8) := mul_comm _ _
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [complexRoot_order 3 (by decide), complexRoot_order 8 (by decide)]; decide)]
    rw [complexRoot_order 3 (by decide), complexRoot_order 8 (by decide)]
  have hp : IsPrimitiveRoot (theta : ℂ) 24 :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr htheta)
  let lambda := cyclicLine g hg theta hp hgo
  have hv : lambda g = theta := cyclicLine_generator g hg theta hp hgo
  have hinj : Function.Injective lambda := by
    intro x y hxy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    rw [map_zpow, map_zpow, hv] at hxy
    rw [zpow_eq_zpow_iff_modEq] at hxy ⊢
    simpa only [htheta, hgo] using hxy
  let Z : L0 := g ^ 16
  let U : L0 := g ^ 9
  have hZ : (Z : G) = z := hz16
  have hU : (U : G) = u := hu9
  have hZval : lambda Z = complexRoot 3 := by
    change lambda (g ^ 16) = _
    rw [map_pow, hv]
    change (complexRoot 3 * complexRoot 8) ^ 16 = _
    rw [mul_pow, ← pow_mod_orderOf (complexRoot 3) 16,
      ← pow_mod_orderOf (complexRoot 8) 16,
      complexRoot_order 3 (by decide), complexRoot_order 8 (by decide)]
    simp
  have hUval : lambda U = complexRoot 8 := by
    change lambda (g ^ 9) = _
    rw [map_pow, hv]
    change (complexRoot 3 * complexRoot 8) ^ 9 = _
    rw [mul_pow, ← pow_mod_orderOf (complexRoot 3) 9,
      ← pow_mod_orderOf (complexRoot 8) 9,
      complexRoot_order 3 (by decide), complexRoot_order 8 (by decide)]
    simp
  refine ⟨by rw [Nat.card_zpowers, hzu], Z, U, hZ, hU,
    lambda, hinj, cyclicLine_field g hg (by decide) theta hp hgo,
    hZval, hUval, ?_, ?_⟩
  · rw [map_mul, hZval, hUval]
    exact root_product
  · intro i
    fin_cases i <;>
      simp [selectedElement, phase, hZval, hUval, root_eight_square,
        root_eight_fourth, Complex.inv_I]

end Feit.E7CyclicTwentyFourLineR36
