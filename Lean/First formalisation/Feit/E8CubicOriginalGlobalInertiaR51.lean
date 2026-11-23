import Feit.OrdinaryInertiaUnramified

/-! Global prime-to-ell root fixation gives inertia membership on the
SAME finite cyclotomic realization and SAME prime ideal. The exact inertia
fixed field and literal coefficient restriction are reused. Both cases,
ell dividing the chosen matrix index and ell prime to it, are included. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclotomicRealisation
open NumberField IsCyclotomicExtension Ideal

variable {G : Type*} [Group G] [Finite G] {X : Irr G}
    (R : FiniteCyclotomicRealisation X.realization)

/-- The original global inertia condition supplies the actual finite
prime inertia premise of the modular multiplicity theorem. -/
theorem coefficientRestriction_mem_inertia_of_prime_to_roots
    (ell : ℕ) (hell : ell.Prime)
    (P : Ideal (𝓞 R.field)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ (m : ℕ), ell.Coprime m → ∀ z : cyclotomicClosure,
      z ^ m = 1 → sigma z = z) :
    R.coefficientRestriction sigma ∈ P.inertia Gal(R.field/ℚ) := by
  letI : NeZero R.index := ⟨R.index_pos.ne'⟩
  letI : Fact ell.Prime := ⟨hell⟩
  letI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (NumberFieldModularSystem.prime_ne_bot R.field P hell)
  have hfinite (m : ℕ) (hm : ell.Coprime m) (z : R.field)
      (hz : z ^ m = 1) : R.coefficientRestriction sigma z = z := by
    apply (IntermediateField.inclusion R.field_le_closure).injective
    exact (R.coefficientRestriction_commutes sigma z).trans
      (hfix m hm _ (by rw [← map_pow, hz, map_one]))
  by_cases hdiv : ell ∣ R.index
  · obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      R.index_pos.ne' ell hell.ne_one
    cases k with
    | zero =>
        simp only [pow_zero, one_mul] at hn
        exact False.elim (hm (hn ▸ hdiv))
    | succ k =>
        letI : NeZero m := ⟨fun hz => hm (hz ▸ dvd_zero ell)⟩
        have hmn : m ∣ R.index := by rw [hn]; exact dvd_mul_left _ _
        have hz : IsPrimitiveRoot (zeta R.index ℚ R.field ^ (R.index / m)) m :=
          IsPrimitiveRoot.pow R.index_pos (zeta_spec R.index ℚ R.field)
            (Nat.div_mul_cancel hmn).symm
        have hmember : R.coefficientRestriction sigma ∈
            (IntermediateField.fixedField (P.inertia Gal(R.field/ℚ))).fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff,
            CyclotomicInertia.fixedField_eq_prime_to_adjoin R.index R.field ell P hn hm]
          apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
            (R.coefficientRestriction sigma)).mpr
          intro z hzmem
          rcases Set.mem_singleton_iff.mp hzmem with rfl
          exact hfinite m (hell.coprime_iff_not_dvd.mpr hm) _ hz.pow_eq_one
        simpa only [IntermediateField.fixingSubgroup_fixedField] using hmember
  · have hidentity : R.coefficientRestriction sigma = 1 := by
      apply AlgEquiv.coe_toAlgHom_injective
      apply ((zeta_spec R.index ℚ R.field).powerBasis ℚ).algHom_ext
      simpa using hfinite R.index (hell.coprime_iff_not_dvd.mpr hdiv)
        (zeta R.index ℚ R.field) (zeta_spec R.index ℚ R.field).pow_eq_one
    rw [hidentity]
    exact (P.inertia Gal(R.field/ℚ)).one_mem

end Feit.FiniteCyclotomicRealisation
