import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-! Inertia restricts to inertia at the actual contracted prime. When
the intermediate number field has ramification index one, the restricted
inertia is trivial. No fixed-field conclusion is supplied as an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.NumberFieldInertiaRestriction
open NumberField Ideal

variable (F E : Type*) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsScalarTower ℚ F E] [IsGalois ℚ F]
    (P : Ideal (𝓞 E))

/-- The literal contraction of the ambient prime to the ring of integers. -/
abbrev contractedPrime : Ideal (𝓞 F) := P.under (𝓞 F)

theorem restrict_mem_inertia {σ : Gal(E/ℚ)}
    (hσ : σ ∈ P.inertia Gal(E/ℚ)) :
    σ.restrictNormal F ∈ (contractedPrime F E P).inertia Gal(F/ℚ) := by
  apply AddSubgroup.mem_inertia.mpr
  intro x
  change algebraMap (𝓞 F) (𝓞 E) ((σ.restrictNormal F) • x - x) ∈ P
  rw [map_sub]
  have he : algebraMap (𝓞 F) (𝓞 E) ((σ.restrictNormal F) • x) =
      σ • (algebraMap (𝓞 F) (𝓞 E) x) := by
    apply Subtype.ext
    exact AlgEquiv.restrictNormal_commutes σ F x.val
  rw [he]
  exact (AddSubgroup.mem_inertia.mp hσ) _

/-- Restriction as an actual homomorphism between the two inertia groups. -/
def restriction : P.inertia Gal(E/ℚ) →*
    (contractedPrime F E P).inertia Gal(F/ℚ) :=
  (((AlgEquiv.restrictNormalHom F).comp (P.inertia Gal(E/ℚ)).subtype)).codRestrict _
    (fun σ => restrict_mem_inertia F E P σ.property)

@[simp] theorem restriction_apply (σ : P.inertia Gal(E/ℚ)) :
    (restriction F E P σ).val = σ.val.restrictNormal F := rfl

variable [P.IsPrime] (p : Ideal ℤ) [p.IsPrime] [P.LiesOver p]
    [PerfectField p.ResidueField]

theorem restrict_eq_one_of_ramificationIdxIn_eq_one
    (he : p.ramificationIdxIn (𝓞 F) = 1) {σ : Gal(E/ℚ)}
    (hσ : σ ∈ P.inertia Gal(E/ℚ)) : σ.restrictNormal F = 1 := by
  have hc : Nat.card ((contractedPrime F E P).inertia Gal(F/ℚ)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(F/ℚ))
      p (contractedPrime F E P)).trans he
  have : Subsingleton ((contractedPrime F E P).inertia Gal(F/ℚ)) :=
    (Nat.card_eq_one_iff_unique.mp hc).1
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨σ.restrictNormal F, restrict_mem_inertia F E P hσ⟩ :
      (contractedPrime F E P).inertia Gal(F/ℚ)) 1)

theorem fixes_of_ramificationIdxIn_eq_one
    (he : p.ramificationIdxIn (𝓞 F) = 1) {σ : Gal(E/ℚ)}
    (hσ : σ ∈ P.inertia Gal(E/ℚ)) (x : F) :
    σ (algebraMap F E x) = algebraMap F E x := by
  rw [← AlgEquiv.restrictNormal_commutes σ F x,
    restrict_eq_one_of_ramificationIdxIn_eq_one F E P p he hσ]
  rfl

include p in
theorem fixes_of_ramificationIdx_eq_one
    (he : (contractedPrime F E P).ramificationIdx ℤ = 1)
    {σ : Gal(E/ℚ)} (hσ : σ ∈ P.inertia Gal(E/ℚ)) (x : F) :
    σ (algebraMap F E x) = algebraMap F E x := by
  apply fixes_of_ramificationIdxIn_eq_one F E P p _ hσ x
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p
    (contractedPrime F E P) Gal(F/ℚ)]
  exact he

include p in
theorem fixes_of_isUnramifiedAt
    [Algebra.IsUnramifiedAt ℤ (contractedPrime F E P)]
    {σ : Gal(E/ℚ)} (hσ : σ ∈ P.inertia Gal(E/ℚ)) (x : F) :
    σ (algebraMap F E x) = algebraMap F E x :=
  fixes_of_ramificationIdx_eq_one F E P p
    (Ideal.ramificationIdx_eq_one _ ℤ) hσ x

end Feit.NumberFieldInertiaRestriction
