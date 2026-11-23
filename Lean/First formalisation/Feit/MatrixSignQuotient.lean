import Feit.SpecialLinearCentralQuotient
import Feit.PrimeFieldMatrixCarrier

/-! The actual quotient of the eight-coordinate special linear group by
plus/minus identity, with derived carrier orders and center intersection. -/

noncomputable section
namespace Feit.MatrixSignQuotient
open Matrix

abbrev I := MatrixNormCarrier.Index (Fin 2)
variable (F : Type*) [Field F]

instance indexEven : Fact (Even (Fintype.card I)) := ⟨by decide⟩

def signs : Subgroup (SpecialLinearGroup I F) where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro x (rfl | rfl) <;> simp

theorem signs_le_center : signs F ≤ Subgroup.center (SpecialLinearGroup I F) := by
  rintro x (rfl | rfl)
  · exact Subgroup.one_mem _
  · apply Subgroup.mem_center_iff.mpr
    intro g
    simp

instance signs_normal : (signs F).Normal :=
  ⟨fun a ha b => by simpa [Subgroup.mem_center_iff.mp (signs_le_center F ha) b] using ha⟩

abbrev Quotient := SpecialLinearGroup I F ⧸ signs F

def projection : SpecialLinearGroup I F →* Quotient F := QuotientGroup.mk' (signs F)

theorem center_preimage (h2 : (2 : F) ≠ 0) :
    (Subgroup.center (Quotient F)).comap (projection F) =
      Subgroup.center (SpecialLinearGroup I F) := by
  apply SpecialLinearCentralQuotient.center_preimage (signs F) (signs_le_center F)
  change (8 : F) ≠ 0
  convert pow_ne_zero 3 h2 using 1
  norm_num

def carrier : Matrix.GeneralLinearGroup (Fin 2) F × Multiplicative F →* Quotient F :=
  (projection F).comp MatrixNormCarrier.carrier

theorem carrier_injective : Function.Injective (carrier F) := by
  apply (injective_iff_map_eq_one (carrier F)).mpr
  intro x hx
  have hz := signs_le_center F ((QuotientGroup.eq_one_iff _).mp hx)
  obtain ⟨c, _, hc⟩ := SpecialLinearGroup.mem_center_iff.mp hz
  exact (MatrixNormCarrier.carrier_scalar x c
    (by simpa [scalar_apply, smul_one_eq_diagonal] using hc.symm)).2

theorem carrier_mem_center_iff (h2 : (2 : F) ≠ 0)
    (x : Matrix.GeneralLinearGroup (Fin 2) F × Multiplicative F) :
    carrier F x ∈ Subgroup.center (Quotient F) ↔ x = 1 := by
  constructor
  · intro hx
    have hz : MatrixNormCarrier.carrier x ∈
        (Subgroup.center (Quotient F)).comap (projection F) := hx
    rw [center_preimage F h2] at hz
    obtain ⟨c, _, hc⟩ := SpecialLinearGroup.mem_center_iff.mp hz
    exact (MatrixNormCarrier.carrier_scalar x c
      (by simpa [scalar_apply, smul_one_eq_diagonal] using hc.symm)).2
  · rintro rfl
    simp

theorem carrier_center_intersection (h2 : (2 : F) ≠ 0) :
    (carrier F).range ⊓ Subgroup.center (Quotient F) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro y ⟨⟨x, rfl⟩, hx⟩
  rw [(carrier_mem_center_iff F h2 x).mp hx, map_one]
  exact Subgroup.one_mem _

theorem carrier_order (x : Matrix.GeneralLinearGroup (Fin 2) F × Multiplicative F) :
    orderOf (carrier F x) = orderOf x :=
  orderOf_injective (carrier F) (carrier_injective F) x

variable (L : Type*) [Field L] [Algebra F L] [Finite F] [Finite L]

/-- The actual source-order carrier survives the quotient, and its entire
product has trivial intersection with the actual quotient center. -/
theorem exists_prime_carrier (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2) :
    ∃ d u : Quotient F,
      orderOf d = PrimeFieldMatrixCarrier.torusOrder p ∧ orderOf u = p ∧ Commute d u ∧
      ∀ r s : ℕ, d ^ r * u ^ s ∈ Subgroup.center (Quotient F) →
        d ^ r * u ^ s = 1 ∧ PrimeFieldMatrixCarrier.torusOrder p ∣ r ∧ p ∣ s := by
  have h2 : (2 : F) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp he
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one
    rw [hp2] at hodd
    exact (by decide : ¬Odd (2 : ℕ)) hodd
  obtain ⟨D, U, hD, hU, hDU, hscalar⟩ :=
    PrimeFieldMatrixCarrier.exists_carrier F L p hp hodd hF hL
  have hpow (r s : ℕ) (hz : projection F (D ^ r * U ^ s) ∈ Subgroup.center (Quotient F)) :
      D ^ r * U ^ s = 1 ∧ PrimeFieldMatrixCarrier.torusOrder p ∣ r ∧ p ∣ s := by
    have hz' : D ^ r * U ^ s ∈ (Subgroup.center (Quotient F)).comap (projection F) := hz
    rw [center_preimage F h2] at hz'
    obtain ⟨c, _, hc⟩ := SpecialLinearGroup.mem_center_iff.mp hz'
    obtain ⟨hc1, hr, hs⟩ := hscalar r s c
      (by simpa [scalar_apply, smul_one_eq_diagonal] using hc.symm)
    refine ⟨?_, hr, hs⟩
    apply Subtype.ext
    simpa [hc1] using hc.symm
  have hD' : orderOf (projection F D) = orderOf D := by
    apply orderOf_eq_orderOf_iff.mpr
    intro r
    constructor
    · intro hr
      have he : projection F (D ^ r * U ^ 0) = 1 := by simpa using hr
      simpa using (hpow r 0 (he ▸ Subgroup.one_mem _)).1
    · intro hr
      simpa only [map_pow, map_one] using congrArg (projection F) hr
  have hU' : orderOf (projection F U) = orderOf U := by
    apply orderOf_eq_orderOf_iff.mpr
    intro s
    constructor
    · intro hs
      have he : projection F (D ^ 0 * U ^ s) = 1 := by simpa using hs
      simpa using (hpow 0 s (he ▸ Subgroup.one_mem _)).1
    · intro hs
      simpa only [map_pow, map_one] using congrArg (projection F) hs
  refine ⟨projection F D, projection F U, hD'.trans hD, hU'.trans hU,
    hDU.map (projection F), ?_⟩
  intro r s hz
  obtain ⟨he, hr, hs⟩ := hpow r s (by simpa using hz)
  exact ⟨by simpa using congrArg (projection F) he, hr, hs⟩

end Feit.MatrixSignQuotient
