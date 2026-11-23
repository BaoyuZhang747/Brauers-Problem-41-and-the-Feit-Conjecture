import Feit.ScalarExtensionHom
import Feit.CyclotomicClosure
import Feit.Ordinary

/-!
# An explicit published cyclotomic-realisation input

Brauer's splitting-field theorem: Serre (1977), section 12.3, Theorem 24
and its corollary, printed page 94; Curtis--Reiner (1962), section 41A,
Theorem 41.1 and the scalar-extension discussion, printed pages 292--294.
The exact editions, hashes and rendered evidence are recorded in
`outputs/formalisation/splitting-field-source-review.json`.

The input below asks for an actual representation of the prescribed dimension
and an actual complex representation equivalence. It does not infer matrix
realisation from containment of character values. It is a proposition, with
no axiom, instance, or asserted inhabitant. Downstream uses remain explicitly
conditional on this published input until the splitting theorem is itself
formalised or imported. No new manuscript conclusion is included in it.
-/

noncomputable section

namespace Feit

section ScalarExtensionTrace

variable {K L G m : Type*} [Field K] [Field L] [Monoid G]
  [Fintype m] [DecidableEq m]

/-- Actual entrywise scalar extension maps the trace character entrywise. -/
theorem coordinateScalarExtension_character (φ : K →+* L)
    (R : Representation K G (m → K)) (g : G) :
    (coordinateScalarExtension φ R).character g = φ (R.character g) := by
  change LinearMap.trace L _ (Matrix.toLin' ((LinearMap.toMatrix' (R g)).map φ)) = _
  rw [Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]
  apply congrArg φ
  exact (LinearMap.trace_eq_matrix_trace K (Pi.basisFun K m) (R g)).symm

end ScalarExtensionTrace

variable (G : Type*) [Group G] [Finite G]

/-- Published background input, restricted to the precise ordinary
irreducible representations needed here. No realization over χ.field is asked for. -/
def BrauerRealisationInput : Prop :=
  ∀ χ : OrdinaryIrreducibleCharacter G,
    ∃ R : Representation cyclotomicClosure G (Fin χ.degree → cyclotomicClosure),
      Nonempty (Representation.Equiv χ.representation
        (coordinateScalarExtension cyclotomicClosure.subtype R))

variable {G}

/-- A chosen realization of this specific character; its equivalence is data. -/
structure CyclotomicCharacterRealisation (χ : OrdinaryIrreducibleCharacter G) where
  representation : Representation cyclotomicClosure G (Fin χ.degree → cyclotomicClosure)
  equivalence : Representation.Equiv χ.representation
    (coordinateScalarExtension cyclotomicClosure.subtype representation)

/-- Choosing the realization uses the explicit published input as a parameter. -/
def BrauerRealisationInput.realise (h : BrauerRealisationInput G)
    (χ : OrdinaryIrreducibleCharacter G) : CyclotomicCharacterRealisation χ :=
  ⟨Classical.choose (h χ), Classical.choice (Classical.choose_spec (h χ))⟩

namespace CyclotomicCharacterRealisation

variable {χ : OrdinaryIrreducibleCharacter G} (R : CyclotomicCharacterRealisation χ)

/-- The chosen matrices afford the originally prescribed ordinary character. -/
theorem affords (g : G) : (R.representation.character g : ℂ) = χ.character g := by
  have h := congrFun (Representation.char_iso R.equivalence) g
  rw [coordinateScalarExtension_character] at h
  exact h.symm

/-- Realization fixes the dimension rather than changing the target character. -/
theorem dimension_pos : 0 < χ.degree := χ.degree_pos

end CyclotomicCharacterRealisation
end Feit
