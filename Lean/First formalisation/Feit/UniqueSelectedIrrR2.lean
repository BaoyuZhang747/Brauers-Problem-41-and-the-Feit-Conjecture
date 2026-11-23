import Feit.IrrGaloisActions
import Feit.CanonicalExtensionNumberField

/-!
# Uniqueness and fixed fields for intrinsically selected actual characters

This is an auxiliary selection principle on actual irreducible trace functions.
Existence, uniqueness, and stability of the selecting predicate are explicit
hypotheses. They are not asserted for a central-defect selector here. Coefficient
conjugation retains the published Brauer-realization input; field containment is
derived from coefficient fixedness, not supplied as a selection hypothesis.
-/

noncomputable section

namespace Feit.Irr

variable {G : Type*} [Group G] [Finite G]

/-- Coefficient conjugation preserves the dimension of an actual realization. -/
@[simp] theorem degree_galoisConjugate_r2 (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) :
    (galoisConjugate h σ χ).degree = χ.degree := by
  rw [galoisConjugate, degree_ofOrdinary]
  exact (h.realise χ.realization).coefficientConjugate_degree σ

/-- Pullback by a group automorphism preserves the actual trace degree. -/
@[simp] theorem degree_domainConjugate_r2 (e : MulAut G) (χ : Irr G) :
    (domainConjugate e χ).degree = χ.degree := by
  have hv := domainConjugate_apply e χ 1
  simpa only [map_one, apply_one, Nat.cast_inj] using hv

/-- A number-field bound is equivalent to fixedness under all coefficient
automorphisms fixing that field. The reverse implication uses the actual
cyclotomic value field and the proved number-field fixed-value criterion. -/
theorem field_le_iff_galois_fixed_numberField_r2 (h : BrauerRealisationInput G)
    (χ : Irr G) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) :
    χ.field ≤ K ↔ ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      galoisConjugate h σ.val χ = χ := by
  constructor
  · intro hχ σ
    apply (galoisConjugate_eq_self_iff h σ.val χ).mpr
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property x
      ((IntermediateField.mem_restrict hK x).mpr (hχ hx))
  · intro hfixed
    have hχ : χ.field ≤ cyclotomicClosure := by
      rw [← χ.realization_field]
      exact χ.realization.hasCyclotomicConductor.le_closure
    apply CanonicalExtensionField.characterField_le_of_numberField_fixed
      (χ : G → ℂ) K hK hχ
    intro σ g
    have hv := congrArg (fun ψ : Irr G => ψ.closureValue g) (hfixed σ)
    rw [closureValue_galoisConjugate h σ.val χ g] at hv
    have hc : characterInField (χ : G → ℂ) hχ g = χ.closureValue g := by
      apply Subtype.ext
      exact (closureValue_coe χ g).symm
    rw [hc]
    exact hv

end Feit.Irr

namespace Feit.UniqueSelectedIrrR2

variable {G : Type*} [Group G] [Finite G]
    (P : Irr G → Prop) (χ : Irr G)

omit [Finite G] in
/-- Uniqueness of a stable intrinsic predicate forces literal domain fixedness. -/
theorem domain_fixed (hχ : P χ) (hunique : ∀ ψ, P ψ → ψ = χ)
    (e : MulAut G) (hstable : ∀ ψ, P ψ → P (Irr.domainConjugate e ψ)) :
    Irr.domainConjugate e χ = χ :=
  hunique _ (hstable χ hχ)

theorem domain_values_fixed (hχ : P χ) (hunique : ∀ ψ, P ψ → ψ = χ)
    (e : MulAut G) (hstable : ∀ ψ, P ψ → P (Irr.domainConjugate e ψ))
    (g : G) : χ (e g) = χ g := by
  have hv := congrArg (fun ψ : Irr G => ψ g) (domain_fixed P χ hχ hunique e hstable)
  simpa only [Irr.domainConjugate_apply] using hv

/-- The same uniqueness argument acts on actual coefficient-conjugate traces. -/
theorem galois_fixed (h : BrauerRealisationInput G)
    (hχ : P χ) (hunique : ∀ ψ, P ψ → ψ = χ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hstable : ∀ ψ, P ψ → P (Irr.galoisConjugate h σ ψ)) :
    Irr.galoisConjugate h σ χ = χ :=
  hunique _ (hstable χ hχ)

theorem coefficient_values_fixed (h : BrauerRealisationInput G)
    (hχ : P χ) (hunique : ∀ ψ, P ψ → ψ = χ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hstable : ∀ ψ, P ψ → P (Irr.galoisConjugate h σ ψ))
    (g : G) : σ (χ.closureValue g) = χ.closureValue g := by
  have hv := congrArg (fun ψ : Irr G => ψ.closureValue g)
    (galois_fixed P χ h hχ hunique σ hstable)
  simpa only [Irr.closureValue_galoisConjugate] using hv

/-- No target-field containment is assumed: stability and uniqueness give
fixedness, and the proved fixed-field theorem supplies containment. -/
theorem field_le (h : BrauerRealisationInput G)
    (hχ : P χ) (hunique : ∀ ψ, P ψ → ψ = χ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure)
    (hstable : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∀ ψ, P ψ → P (Irr.galoisConjugate h σ.val ψ)) : χ.field ≤ K := by
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 h χ K hK).mpr
  intro σ
  exact galois_fixed P χ h hχ hunique σ.val (hstable σ)

/-- A genuinely unique selected character retains its intrinsic predicate and
is fixed under the supplied domain automorphisms and coefficient field fixers.
This packages the consequences only; it does not establish a selector's
existence, uniqueness or stability. -/
theorem exists_unique_fixed (h : BrauerRealisationInput G)
    (hexists : ∃! ψ : Irr G, P ψ) (D : Subgroup (MulAut G))
    (hdom : ∀ e : D, ∀ ψ, P ψ → P (Irr.domainConjugate e.val ψ))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure)
    (hcoeff : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∀ ψ, P ψ → P (Irr.galoisConjugate h σ.val ψ)) :
    ∃! ψ : Irr G, P ψ ∧
      (∀ e : D, Irr.domainConjugate e.val ψ = ψ) ∧ ψ.field ≤ K := by
  obtain ⟨ψ, hψ, huniq⟩ := hexists
  refine ⟨ψ, ⟨hψ, ?_, field_le P ψ h hψ huniq K hK hcoeff⟩, ?_⟩
  · intro e
    exact domain_fixed P ψ hψ huniq e.val (hdom e)
  · intro η hη
    exact huniq η hη.1

end Feit.UniqueSelectedIrrR2
