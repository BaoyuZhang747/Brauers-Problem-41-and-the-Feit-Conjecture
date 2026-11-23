import Feit.NumberFieldInertiaRestriction
import Feit.CyclotomicInertiaPrimeRemoval

/-! Unramified intermediate cyclotomic number fields are fixed by ambient
inertia. Combined with the proved inertia fixed-field calculation, this
removes the entire corresponding prime-power factor of the ambient index.
The input is an actual ramification index, not an inertia-fixedness premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicInertia
open NumberField IsCyclotomicExtension Ideal

variable (n : ℕ) [NeZero n] (E : IntermediateField ℚ ℂ) [NumberField E]
    [IsCyclotomicExtension {n} ℚ E]
    (p : ℕ) [Fact (Nat.Prime p)] (P : Ideal (𝓞 E)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})]

include n in
theorem inertia_le_fixingSubgroup_of_ramificationIdxIn_eq_one
    (F : IntermediateField ℚ ℂ) (hFE : F ≤ E)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    P.inertia Gal(E/ℚ) ≤ (IntermediateField.restrict hFE).fixingSubgroup := by
  let : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  let : IsScalarTower ℚ F E := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  let : NumberField F := NumberField.of_tower ℚ E F
  let : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {n} ℚ E
  let : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F E
  let : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))
  intro σ hσ
  apply (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr
  intro x hx
  let y : F := ⟨((x : E) : ℂ), (IntermediateField.mem_restrict hFE x).mp hx⟩
  exact NumberFieldInertiaRestriction.fixes_of_ramificationIdxIn_eq_one F E P
    (Ideal.span {(p : ℤ)}) he hσ y

include P in
theorem le_cyclotomicField_of_ramificationIdxIn_eq_one
    {k m : ℕ} [NeZero m] (hn : n = p ^ (k + 1) * m) (hm : ¬ p ∣ m)
    (F : IntermediateField ℚ ℂ) (hFE : F ≤ E)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    F ≤ cyclotomicField m :=
  le_cyclotomicField_of_inertia_fixes n E p P hn hm F hFE
    (inertia_le_fixingSubgroup_of_ramificationIdxIn_eq_one n E p P F hFE he)

end Feit.CyclotomicInertia
