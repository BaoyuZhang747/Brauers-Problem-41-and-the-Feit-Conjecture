import Feit.CyclotomicClosureFiniteRootActionR6
import Mathlib.FieldTheory.Galois.Infinite

/-! A prescribed-exponent subgroup criterion determines its actual fixed field.
The subgroup and original root value remain explicit. The criterion is an
auxiliary hypothesis to be supplied by the actual character-packet theorem;
this module does not assume any character field or identify individual
constituent fields. One simultaneous exponent on lcm(N,r) compares the action
on the original value with a primitive r-th root. The final equality uses
infinite Galois correspondence inside the actual cyclotomic closure.
No automorphism of all complex numbers is extended or assumed. -/

noncomputable section
namespace Feit.CyclotomicPacketFixedFieldR6

theorem primitive_pow_eq_self_iff {r : ℕ} (hr : 0 < r)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ r) (u : ℕ) :
    ζ ^ u = ζ ↔ (r : ℤ) ∣ (u : ℤ) - 1 := by
  rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ (hζ.ne_zero hr.ne'),
    zpow_natCast, zpow_one, div_eq_one_iff_eq (hζ.ne_zero hr.ne')]

variable (S : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
  (w : cyclotomicClosure) (N : ℕ) (hN : 0 < N) (hw : w ^ N = 1)
  (r : ℕ) (hr : 0 < r)
  (criterion : ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ),
    σ w = w ^ u → (σ ∈ S ↔ (r : ℤ) ∣ (u : ℤ) - 1))

include hN hw hr criterion in
theorem eq_fixingSubgroup_of_exponent_criterion
    (ζ : cyclotomicClosure) (hζ : IsPrimitiveRoot ζ r) :
    S = (IntermediateField.adjoin ℚ {ζ}).fixingSubgroup := by
  apply Subgroup.ext
  intro σ
  have hwM : w ^ Nat.lcm N r = 1 := by
    obtain ⟨j, hj⟩ := Nat.dvd_lcm_left N r
    rw [hj, pow_mul, hw, one_pow]
  have hzM : ζ ^ Nat.lcm N r = 1 := by
    obtain ⟨j, hj⟩ := Nat.dvd_lcm_right N r
    rw [hj, pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨u, _, _, hu⟩ :=
    CyclotomicClosureFiniteRootActionR6.exists_root_power_action
      (Nat.lcm N r) (Nat.lcm_pos hN hr) σ
  have hfix : σ ∈ (IntermediateField.adjoin ℚ {ζ}).fixingSubgroup ↔ σ ζ = ζ := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    simpa only [AlgEquiv.smul_def, Set.mem_singleton_iff, forall_eq] using
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
        (F := ℚ) (E := cyclotomicClosure) (S := {ζ})
        (M := cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) σ)
  rw [hfix, hu ζ hzM, primitive_pow_eq_self_iff hr hζ]
  exact criterion σ u (hu w hwM)

include hN hw hr criterion in
theorem fixedField_map_eq_cyclotomic :
    (IntermediateField.fixedField S).map cyclotomicClosure.val = cyclotomicField r := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ cyclotomicClosure
    (Set.mem_univ r) hr.ne'
  rw [eq_fixingSubgroup_of_exponent_criterion S w N hN hw r hr criterion ζ hζ,
    InfiniteGalois.fixedField_fixingSubgroup]
  exact (IntermediateField.adjoin_map ℚ {ζ} cyclotomicClosure.val).trans (by
    simpa only [Set.image_singleton] using
      (cyclotomicField_eq_adjoin_primitiveRoot hr
        (hζ.map_of_injective (f := cyclotomicClosure.val) Subtype.val_injective)).symm)

end Feit.CyclotomicPacketFixedFieldR6
