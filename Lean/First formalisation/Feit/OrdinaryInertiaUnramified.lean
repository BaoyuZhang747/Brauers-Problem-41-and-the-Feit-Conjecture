import Feit.CyclotomicInertiaUnramified
import Feit.OrdinaryIntegralReturn
import Feit.NumberFieldPrimeResidue

/-! If every element of an actual prime inertia group fixes the prescribed
ordinary character, its literal generated value field has ramification index
one at that rational prime. No conductor or unramifiedness conclusion is an
input. A second endpoint accepts the actual whole-closure character action;
surjectivity of finite normal restriction supplies every finite inertia lift. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit
open NumberField IsCyclotomicExtension Ideal

theorem characterField_ramificationIdxIn_eq_one_of_inertia_fixes
    {G : Type*} (χ : G → ℂ) (n : ℕ) [NeZero n]
    (E : IntermediateField ℚ ℂ) [NumberField E] [IsCyclotomicExtension {n} ℚ E]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hχ : characterField χ ≤ E)
    (hfix : ∀ σ : Gal(E/ℚ), σ ∈ P.inertia Gal(E/ℚ) →
      ∀ g, σ (characterInField χ hχ g) = characterInField χ hχ g) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (characterField χ)) = 1 := by
  apply CyclotomicInertia.ramificationIdxIn_eq_one_of_inertia_fixes n E p P
    (characterField χ) hχ
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff,
    restrict_characterField_eq_adjoin_characterInField χ hχ]
  exact (fixes_adjoin_range_iff (characterInField χ hχ) σ).mpr (hfix σ hσ)

namespace FiniteCyclotomicRealisation

private theorem eq_of_value_eq {K : IntermediateField ℚ ℂ} (x y : K)
    (h : (x : ℂ) = (y : ℂ)) : x = y := Subtype.ext h

variable {G : Type*} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)

omit [Finite G] in
theorem irr_field_le : X.field ≤ R.field := by
  simpa only [OrdinaryIrreducibleCharacter.field, Irr.field, X.realization_character]
    using R.character_field_le

omit [Finite G] in
theorem trace_eq_characterInField (g : G) :
    R.representation.character g = characterInField (X : G → ℂ) R.irr_field_le g :=
  eq_of_value_eq _ _ ((R.affords g).trans (congrFun X.realization_character g))

omit [Finite G] in
theorem coefficientRestriction_surjective : Function.Surjective R.coefficientRestriction := by
  let : Algebra R.field cyclotomicClosure :=
    (IntermediateField.inclusion R.field_le_closure).toAlgebra
  let : IsScalarTower ℚ R.field cyclotomicClosure :=
    IsScalarTower.of_algHom (IntermediateField.inclusion R.field_le_closure)
  exact AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := R.field)
    (E := cyclotomicClosure)

variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 R.field)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [Finite G] in
theorem characterField_unramified_of_inertia_trace_fixed
    (hfix : ∀ σ : Gal(R.field/ℚ), σ ∈ P.inertia Gal(R.field/ℚ) →
      ∀ g, σ (R.representation.character g) = R.representation.character g) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 X.field) = 1 := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (NumberFieldModularSystem.prime_ne_bot R.field P (Fact.out : p.Prime))
  apply characterField_ramificationIdxIn_eq_one_of_inertia_fixes (X : G → ℂ)
    R.index R.field p P R.irr_field_le
  intro σ hσ g
  rw [← R.trace_eq_characterInField]
  exact hfix σ hσ g

/-- Actual ordinary-character fixedness of all closure lifts of finite inertia
implies unramifiedness of the original character field. -/
theorem characterField_unramified_of_inertia_fixed
    (h : BrauerRealisationInput G)
    (hfix : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      R.coefficientRestriction σ ∈ P.inertia Gal(R.field/ℚ) →
      Irr.galoisConjugate h σ X = X) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 X.field) = 1 := by
  apply R.characterField_unramified_of_inertia_trace_fixed p P
  intro δ hδ g
  obtain ⟨σ, hσ⟩ := R.coefficientRestriction_surjective δ
  have he : Irr.galoisConjugate h σ X = X.twist 1 := by
    simpa using hfix σ (by simpa only [hσ] using hδ)
  have ht := R.finite_trace_return h σ 1 he g
  rw [hσ] at ht
  have hline : (R.fieldLine (1 : G →* ℂˣ) g : R.field) = 1 := by
    apply Subtype.ext
    rfl
  simpa only [hline, one_mul] using ht

/-- The local unramifiedness predicate at every prime of the character field
above the specified rational prime, not only its ramification index. -/
theorem isUnramifiedAt_characterField_of_inertia_fixed
    (h : BrauerRealisationInput G)
    (hfix : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      R.coefficientRestriction σ ∈ P.inertia Gal(R.field/ℚ) →
      Irr.galoisConjugate h σ X = X)
    (Q : Ideal (𝓞 X.field)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] : Algebra.IsUnramifiedAt ℤ Q := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  let : Algebra X.field R.field := (IntermediateField.inclusion R.irr_field_le).toRingHom.toAlgebra
  let : IsScalarTower ℚ X.field R.field :=
    IsScalarTower.of_algHom (IntermediateField.inclusion R.irr_field_le)
  let : NumberField X.field := NumberField.of_tower ℚ R.field X.field
  let : IsAbelianGalois ℚ R.field :=
    IsCyclotomicExtension.isAbelianGalois {R.index} ℚ R.field
  let : IsAbelianGalois ℚ X.field := IsAbelianGalois.tower_bot ℚ X.field R.field
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx
    (Ideal.span {(p : ℤ)}) Q Gal(X.field/ℚ)]
  exact R.characterField_unramified_of_inertia_fixed p P h hfix

end FiniteCyclotomicRealisation
end Feit
