import Feit.UniqueSelectedIrrR2
import Feit.VirtualDeterminantGalois

/-!
# Actual virtual multiplicities as Galois-stable selection data

An integral virtual character is the existing finite integral combination of
actual irreducible trace functions. Its coefficients are the signed character
pairings already proved by orthogonality. Rational trace values force its
coefficient Galois action to be fixed, hence preserve each signed coefficient
along the Galois orbit of an irreducible. The actual irreducible degree is also
preserved. Predicates on these two integers are therefore stable.

The final selection conclusions remain conditional on actual uniqueness. No
central-defect theorem, block relation, or arbitrary replacement for character
multiplicity is introduced.
-/

noncomputable section

namespace Feit.VirtualCharacter

variable {G : Type*} [Group G] [Finite G]

/-- Coefficient relabeling is computed at the actual conjugate irreducible. -/
theorem galois_coefficient_at_conjugate_r2 (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : VirtualCharacter G) (χ : Irr G) :
    galois h σ v (Irr.galoisConjugate h σ χ) = v χ :=
  Finsupp.mapDomain_apply (Irr.galoisEquiv h σ).injective v χ

/-- Fixed literal virtual trace values preserve signed multiplicities. -/
theorem coefficient_conjugate_of_values_fixed_r2 (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : VirtualCharacter G)
    (hv : ∀ g, σ (closureCharacter v g) = closureCharacter v g)
    (χ : Irr G) : v (Irr.galoisConjugate h σ χ) = v χ := by
  rw [← galois_coefficient_at_conjugate_r2 h σ v χ, galois_eq_self h σ v hv]

/-- Rationality is stated on the actual complex virtual trace. -/
def RationalValuesR2 (v : VirtualCharacter G) : Prop :=
  ∀ g, ∃ r : ℚ, character v g = (r : ℂ)

theorem rational_closure_values_fixed_r2 (v : VirtualCharacter G)
    (hv : RationalValuesR2 v)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : G) :
    σ (closureCharacter v g) = closureCharacter v g := by
  obtain ⟨r, hr⟩ := hv g
  have hc : closureCharacter v g = algebraMap ℚ cyclotomicClosure r := by
    apply Subtype.ext
    simpa using hr
  rw [hc]
  exact σ.commutes r

theorem galois_eq_self_of_rational_r2 (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : VirtualCharacter G) (hv : RationalValuesR2 v) : galois h σ v = v :=
  galois_eq_self h σ v (rational_closure_values_fixed_r2 v hv σ)

theorem coefficient_conjugate_of_rational_r2 (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : VirtualCharacter G) (hv : RationalValuesR2 v) (χ : Irr G) :
    v (Irr.galoisConjugate h σ χ) = v χ :=
  coefficient_conjugate_of_values_fixed_r2 h σ v
    (rational_closure_values_fixed_r2 v hv σ) χ

/-- The actual integral virtual degree is also coefficient-Galois invariant. -/
@[simp] theorem degree_galois_r2 (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G) :
    degree (galois h σ v) = degree v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n => simp

/-- The selector depends on the literal signed coefficient and actual degree.
`C` can express oddness or a prescribed sign; `D` can express a degree type. -/
def coefficientDegreePredicateR2 (v : VirtualCharacter G)
    (C : ℤ → Prop) (D : ℕ → Prop) (χ : Irr G) : Prop :=
  C (v χ) ∧ D χ.degree

theorem coefficientDegreePredicate_galois_iff_r2
    (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : VirtualCharacter G)
    (hv : ∀ g, σ (closureCharacter v g) = closureCharacter v g)
    (C : ℤ → Prop) (D : ℕ → Prop) (χ : Irr G) :
    coefficientDegreePredicateR2 v C D (Irr.galoisConjugate h σ χ) ↔
      coefficientDegreePredicateR2 v C D χ := by
  unfold coefficientDegreePredicateR2
  rw [coefficient_conjugate_of_values_fixed_r2 h σ v hv χ,
    Irr.degree_galoisConjugate_r2]

theorem coefficientDegreePredicate_rational_galois_iff_r2
    (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : VirtualCharacter G) (hv : RationalValuesR2 v)
    (C : ℤ → Prop) (D : ℕ → Prop) (χ : Irr G) :
    coefficientDegreePredicateR2 v C D (Irr.galoisConjugate h σ χ) ↔
      coefficientDegreePredicateR2 v C D χ :=
  coefficientDegreePredicate_galois_iff_r2 h σ v
    (rational_closure_values_fixed_r2 v hv σ) C D χ

/-- Uniqueness within the prescribed degree type is enough; uniqueness among
all constituents is not required. Stability has been proved from actual values. -/
theorem selected_field_le_of_rational_r2 (h : BrauerRealisationInput G)
    (v : VirtualCharacter G) (hv : RationalValuesR2 v)
    (C : ℤ → Prop) (D : ℕ → Prop) (χ : Irr G)
    (hχ : coefficientDegreePredicateR2 v C D χ)
    (hunique : ∀ ψ, coefficientDegreePredicateR2 v C D ψ → ψ = χ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) : χ.field ≤ K := by
  apply UniqueSelectedIrrR2.field_le (coefficientDegreePredicateR2 v C D)
    χ h hχ hunique K hK
  intro σ ψ hψ
  exact (coefficientDegreePredicate_rational_galois_iff_r2
    h σ.val v hv C D ψ).mpr hψ

/-- In fact such a unique selection from a rational virtual trace is rational. -/
theorem selected_field_eq_bot_of_rational_r2 (h : BrauerRealisationInput G)
    (v : VirtualCharacter G) (hv : RationalValuesR2 v)
    (C : ℤ → Prop) (D : ℕ → Prop) (χ : Irr G)
    (hχ : coefficientDegreePredicateR2 v C D χ)
    (hunique : ∀ ψ, coefficientDegreePredicateR2 v C D ψ → ψ = χ) :
    χ.field = ⊥ :=
  le_antisymm (selected_field_le_of_rational_r2 h v hv C D χ hχ hunique ⊥ bot_le) bot_le

/-- The source-facing odd signed multiplicity case, with the degree type
left as an explicit predicate on the actual natural-number degree. -/
theorem odd_multiplicity_degree_field_eq_bot_r2 (h : BrauerRealisationInput G)
    (v : VirtualCharacter G) (hv : RationalValuesR2 v)
    (D : ℕ → Prop) (χ : Irr G) (hodd : Odd (v χ)) (hdegree : D χ.degree)
    (hunique : ∀ ψ : Irr G, Odd (v ψ) → D ψ.degree → ψ = χ) : χ.field = ⊥ := by
  apply selected_field_eq_bot_of_rational_r2 h v hv Odd D χ ⟨hodd, hdegree⟩
  intro ψ hψ
  exact hunique ψ hψ.1 hψ.2

end Feit.VirtualCharacter
