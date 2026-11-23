import Feit.IrrGaloisActions

/-! A signed equality through the SAME coefficient-equivariant operator
implies containment of the actual complex character fields. No fixed-series,
chosen character correspondence or field-containment premise is used. This
is the elementary Galois step needed by the precise DL source consumer. -/

noncomputable section
namespace Feit.SignedGaloisOperatorFieldR7

universe u
variable {G M : Type u} [Group G] [Group M] [Finite G] [Finite M]
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (G → cyclotomicClosure))
  (chi : Irr G) (beta : Irr M) (k : ℕ)
  (heq : ∀ g, chi g=((-1:cyclotomicClosure)^k*R beta.closureValue g : ℂ))

include heq in
theorem closure_equality (g : G) :
    chi.closureValue g=(-1:cyclotomicClosure)^k*R beta.closureValue g := by
  apply Subtype.ext
  simpa using heq g

variable (hR : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : G),
  R (fun m => sigma (beta.closureValue m)) g=sigma (R beta.closureValue g))

include heq hR in
theorem fixed_values (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hbeta : ∀m,sigma (beta.closureValue m)=beta.closureValue m) (g : G) :
    sigma (chi.closureValue g)=chi.closureValue g := by
  rw [closure_equality R chi beta k heq, map_mul, map_pow, map_neg, map_one,
    ←hR sigma g]
  have hf : (fun m => sigma (beta.closureValue m))=beta.closureValue := funext hbeta
  rw [hf]

include heq hR in
theorem field_le : chi.field≤beta.field := by
  have hj : beta.realization.field=beta.realization.field⊔chi.realization.field := by
    apply OrdinaryIrreducibleCharacter.field_compositum_of_relative_fixedness
      chi.realization beta.realization beta.realization le_rfl
    intro sigma hsigma
    have hb := (beta.realization.fixes_field_iff_fixes_closureCharacter sigma).mp hsigma
    have hc : ∀g,sigma (chi.realization.closureCharacter g)=chi.realization.closureCharacter g :=
      fixed_values R chi beta k heq hR sigma hb
    exact ⟨fun _ => hb,fun _ => hc⟩
  simpa only [Irr.realization_field] using
    (show chi.realization.field≤beta.realization.field from le_sup_right.trans hj.ge)

end Feit.SignedGaloisOperatorFieldR7
