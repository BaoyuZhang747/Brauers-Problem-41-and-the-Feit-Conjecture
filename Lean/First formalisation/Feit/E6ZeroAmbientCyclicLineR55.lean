import Feit.E6ZeroNeutralUpperLangR55
import Feit.E6LiteralNormalRestrictionR44

/-! Carry the SAME transported cyclic line into the literal semidirect
ambient used by the matched caller. The inverse of the retained inl
subgroup equivalence preserves every value and hence the exact field.
There is no second existential line or replacement primitive root. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroAmbientCyclicLineR55

variable {N Q : Type*} [Group N] [Group Q] (action : Q →* MulAut N) (a : N)

abbrev lower : Subgroup (N ⋊[action] Q) :=
  E6LiteralNormalRestrictionR44.embedded action (Subgroup.zpowers a)

def line (lambda : Subgroup.zpowers a →* ℂˣ) : lower action a →* ℂˣ :=
  lambda.comp (E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a)).symm.toMonoidHom

def generator : lower action a :=
  E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a)
    ⟨a, Subgroup.mem_zpowers a⟩

theorem generator_value : (generator action a : N ⋊[action] Q) = SemidirectProduct.inl a := rfl

theorem lower_eq_zpowers : lower action a =
    Subgroup.zpowers (SemidirectProduct.inl a : N ⋊[action] Q) := by
  change (Subgroup.zpowers a).map (SemidirectProduct.inl : N →* N ⋊[action] Q) = _
  exact MonoidHom.map_zpowers _ a

/-- Every point of the original line has its literal image value. -/
theorem line_value (lambda : Subgroup.zpowers a →* ℂˣ) (x : Subgroup.zpowers a) :
    line action a lambda
      (E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a) x) = lambda x := by
  change lambda ((E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a)).symm
    (E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a) x)) = lambda x
  rw [MulEquiv.symm_apply_apply]

/-- The exact field follows from the SAME inverse equivalence. -/
theorem line_field (lambda : Subgroup.zpowers a →* ℂˣ) :
    characterField (fun x => (line action a lambda x : ℂ)) =
      characterField (fun x => (lambda x : ℂ)) := by
  change characterField ((fun x => (lambda x : ℂ)) ∘
    (E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a)).symm) = _
  exact characterField_comp_eq_of_surjective _ _
    (E6LiteralNormalRestrictionR44.normalEquiv action (Subgroup.zpowers a)).symm.surjective

/-- Preserve the precise power used in the actual Lang/phase equality. -/
theorem line_power_value (lambda : Subgroup.zpowers a →* ℂˣ) (k r : ℕ) :
    line action a lambda ((generator action a ^ k) ^ r) =
      lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ k) ^ r) := by
  have h := line_value action a lambda
    ((⟨a, Subgroup.mem_zpowers a⟩ ^ k) ^ r)
  simpa only [map_pow, generator] using h

end Feit.E6ZeroAmbientCyclicLineR55
