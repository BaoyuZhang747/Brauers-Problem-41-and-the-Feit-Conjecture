import Feit.VirtualMultiplicityFieldModelR12
import Feit.VirtualMultiplicityModelExtensionR12
import Feit.ModularCyclicExtension
import Mathlib.Tactic.Trace

/-! The literal virtual multiplicity-one extension criterion. The original
representations over the prescribed field and their signed coefficients
are retained. The normal model, its intertwiners and its projective factor
are all constructed internally. The number-field case is a specialization
of this statement for an arbitrary intermediate field of C over Q. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.VirtualFieldExtensionStepDiagnosticR13
open Representation

variable {A J : Type} [Group A] [Fintype A] [Fintype J]
  (N : Subgroup A) [N.Normal] (k : IntermediateField ℚ ℂ)
  (ρ : Irr N) (hρ : ρ.field ≤ k)
  (d : J → ℕ) (V : ∀ j, Representation k A (Fin (d j) → k)) (a : J → ℤ)

include hρ in
theorem exists_extension
    (hinv : ∀ g : A, ∀ x : N, ρ (conjugationAction N g x) = ρ x)
    (hvirtual : ∑ j, (a j : ℂ) * characterInnerProduct (ρ : N → ℂ)
      (coordinateScalarExtension k.subtype ((V j).comp N.subtype)).character = 1) :
    ∃ (n : ℕ) (T : Representation k A (Fin n → k)),
      IsIrreducible T ∧ IsIrreducible (coordinateScalarExtension k.subtype T) ∧
      ∀ x : N, (coordinateScalarExtension k.subtype T).character (x : A) = ρ x := by
  classical
  trace "VF_STEP before_model"
  obtain ⟨n, R, hR, hRC, hc⟩ :=
    VirtualMultiplicityFieldModelR12.exists_model k ρ hρ d
      (fun j => (V j).comp N.subtype) a hvirtual
  trace "VF_STEP after_model"
  letI : IsIrreducible R := hR
  letI : IsIrreducible (coordinateScalarExtension k.subtype R) := hRC
  trace "VF_STEP before_hi"
  have hi : ∀ g : A, ∀ x : N,
      (coordinateScalarExtension k.subtype R).character (conjugationAction N g x) =
        (coordinateScalarExtension k.subtype R).character x := by
    trace "VF_STEP hi_body"
    simpa only [hc] using hinv
  trace "VF_STEP after_hi_before_hv"
  have hv : ∑ j, (a j : ℂ) * characterInnerProduct
      (coordinateScalarExtension k.subtype R).character
      (coordinateScalarExtension k.subtype ((V j).comp N.subtype)).character = 1 := by
    trace "VF_STEP hv_body"
    simpa only [hc] using hvirtual
  trace "VF_STEP after_hv_before_extension"
  obtain ⟨T, ht⟩ := VirtualMultiplicityModelExtensionR12.exists_extension
    k.subtype N n R d V a hi hv
  trace "VF_STEP after_extension_before_htC"
  have htC : (coordinateScalarExtension k.subtype T).comp N.subtype =
      coordinateScalarExtension k.subtype R := by
    trace "VF_STEP htC_body"
    change coordinateScalarExtension k.subtype (T.comp N.subtype) = _
    rw [ht]
  trace "VF_STEP after_htC_before_instances"
  letI : IsIrreducible (T.comp N.subtype) := by rw [ht]; exact hR
  letI : IsIrreducible ((coordinateScalarExtension k.subtype T).comp N.subtype) := by
    rw [htC]; exact hRC
  trace "VF_STEP after_instances_before_refine"
  refine ⟨n, T, ModularCyclicExtension.irreducible_of_restriction N T,
    ModularCyclicExtension.irreducible_of_restriction N
      (coordinateScalarExtension k.subtype T), ?_⟩
  trace "VF_STEP restriction_character_goal"
  intro x
  change ((coordinateScalarExtension k.subtype T).comp N.subtype).character x = ρ x
  rw [htC, hc]

end Feit.VirtualFieldExtensionStepDiagnosticR13
