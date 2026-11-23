import Feit.OrdinaryIntegralReturn
import Feit.CyclotomicInertiaFixedField
import Feit.NumberFieldInertiaRestriction
import Feit.LinearCharacterGalois

/-! Arithmetic fixedness for the actual coefficient inertia of a prescribed
ordinary character. Prime-to-residue-characteristic roots and quotient lines
are fixed, and an unramified intermediate value field is fixed. The quotient
line assertion uses its exponent; cyclicity is required only to replace that
exponent by the quotient order. No coefficient-fixedness premise is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclotomicRealisation
open NumberField

variable {G : Type*} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [Finite G] [Fact p.Prime] in
/-- A literal root in the fixed coefficient field is fixed by actual inertia. -/
theorem inertia_fixes_root {m : ℕ} [NeZero m] (hm : m ∣ R.index)
    (hp : p.Coprime m) {z : R.field} (hz : z ^ m = 1)
    {δ : R.field ≃ₐ[ℚ] R.field} (hδ : δ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) :
    δ z = z := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  exact CyclotomicInertia.inertia_fixes_prime_to_root R.index R.field p P hm hp hz hδ

omit [Finite G] [Fact p.Prime] in
/-- Restriction to the finite coefficient field transports actual root fixedness
back to the cyclotomic closure. -/
theorem closure_inertia_fixes_root {m : ℕ} [NeZero m] (hm : m ∣ R.index)
    (hp : p.Coprime m) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : R.coefficientRestriction σ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field))
    (z : cyclotomicClosure) (hz : z ^ m = 1) : σ z = z := by
  have hzC : (z : ℂ) ^ m = 1 := congrArg (fun w : cyclotomicClosure => (w : ℂ)) hz
  let x : R.field := ⟨z, cyclotomicField_le_of_dvd hm
    (mem_cyclotomicField_of_pow_eq_one hzC)⟩
  have hx : x ^ m = 1 := Subtype.ext hzC
  have he : IntermediateField.inclusion R.field_le_closure x = z := Subtype.ext rfl
  rw [← he, ← R.coefficientRestriction_commutes,
    R.inertia_fixes_root p P hm hp hx hσ]

/-- Every actual quotient line is fixed when its exponent is prime to p.
This assertion also covers noncyclic finite quotients. -/
theorem closure_inertia_fixes_quotient_line (N : Subgroup G) [N.Normal]
    (hp : p.Coprime (Monoid.exponent (G ⧸ N)))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : R.coefficientRestriction σ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field))
    (ℓ : G ⧸ N →* ℂˣ) : LinearCharacterGalois.coefficient σ ℓ = ℓ := by
  let : NeZero (Monoid.exponent (G ⧸ N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  apply MonoidHom.ext
  intro q
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  rw [R.closure_inertia_fixes_root p P
    ((Group.exponent_quotient_dvd N).trans R.exponent_dvd) hp σ hσ _
    (IntegralFiniteLine.value_pow_exponent (LinearCharacterGalois.closure ℓ) q)]
  exact LinearCharacterGalois.closure_coe ℓ q

/-- In the cyclic case, the quotient order itself divides the fixed field's
index, so every root needed by the return-homomorphism construction is fixed. -/
theorem closure_inertia_fixes_cyclic_quotient_roots
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (hp : p.Coprime (Nat.card (G ⧸ N)))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : R.coefficientRestriction σ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field))
    (z : cyclotomicClosure) (hz : z ^ Nat.card (G ⧸ N) = 1) : σ z = z := by
  let : NeZero (Nat.card (G ⧸ N)) := ⟨Nat.card_pos.ne'⟩
  apply R.closure_inertia_fixes_root p P _ hp σ hσ z hz
  rw [← IsCyclic.exponent_eq_card]
  exact (Group.exponent_quotient_dvd N).trans R.exponent_dvd

omit [Finite G] in
/-- Actual unramifiedness of any intermediate value field forces the entire
inverse image of finite inertia to fix that field pointwise. -/
theorem closure_inertia_fixes_unramified_field
    (K : IntermediateField ℚ ℂ) (hK : K ≤ R.field)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : R.coefficientRestriction σ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) :
    FixesFieldInCyclotomicClosure K σ := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  let : Algebra K R.field := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  let : IsScalarTower ℚ K R.field := IsScalarTower.of_algHom (IntermediateField.inclusion hK)
  let : NumberField K := NumberField.of_tower ℚ R.field K
  let : IsAbelianGalois ℚ R.field := IsCyclotomicExtension.isAbelianGalois {R.index} ℚ R.field
  let : IsAbelianGalois ℚ K := IsAbelianGalois.tower_bot ℚ K R.field
  let : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))
  intro z hz
  let x : K := ⟨z, hz⟩
  have hx := NumberFieldInertiaRestriction.fixes_of_ramificationIdxIn_eq_one K R.field P
    (Ideal.span {(p : ℤ)}) he hσ x
  have heq : IntermediateField.inclusion R.field_le_closure (algebraMap K R.field x) = z :=
    Subtype.ext rfl
  rw [← heq, ← R.coefficientRestriction_commutes, hx]

end Feit.FiniteCyclotomicRealisation
