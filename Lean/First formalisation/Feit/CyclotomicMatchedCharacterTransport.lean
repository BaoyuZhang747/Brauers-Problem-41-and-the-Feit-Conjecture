import Feit.CyclotomicMatchedPairs
import Feit.CharacterTransport

/-!
# Prescribed normal-character transport without changing coefficient matrices

Character equality can identify a constructed irreducible normal trace with
the manuscript's prescribed character. All coefficient representations,
centralizer scalars and simultaneous return matrices are retained literally.
-/

noncomputable section
namespace Feit

namespace OrdinaryIrreducibleCharacter

variable {G T : Type*} [Group G] [Group T]

theorem field_eq_of_equiv_trace (χ : OrdinaryIrreducibleCharacter G)
    (ψ : OrdinaryIrreducibleCharacter T) (e : G ≃* T)
    (h : ∀ g, χ.character g = ψ.character (e g)) : χ.field = ψ.field := by
  change characterField χ.character = characterField ψ.character
  rw [show χ.character = ψ.character ∘ e from funext h]
  exact characterField_comp_eq_of_surjective ψ.character e e.surjective

theorem conductor_eq_of_equiv_trace (χ : OrdinaryIrreducibleCharacter G)
    (ψ : OrdinaryIrreducibleCharacter T) (e : G ≃* T)
    (h : ∀ g, χ.character g = ψ.character (e g)) :
    characterConductor χ.character = characterConductor ψ.character :=
  congrArg conductor (χ.field_eq_of_equiv_trace ψ e h)

end OrdinaryIrreducibleCharacter

namespace CyclotomicMatchedPairData

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)

/-- Replace only the named normal character by its equal trace. -/
def withNormalCharacter (ψ : OrdinaryIrreducibleCharacter N)
    (h : ψ.character = θ.character) : CyclotomicMatchedPairData N H ψ A where
  alpha := P.alpha
  geometry := P.geometry
  action := P.action
  action_surjective := P.action_surjective
  action_conjugation := P.action_conjugation
  action_kernel := P.action_kernel
  inner_mem := P.inner_mem
  theta_invariant a x := by rw [h]; exact P.theta_invariant a x
  upperDimension := P.upperDimension
  lowerDimension := P.lowerDimension
  upper := P.upper
  lower := P.lower
  upper_affords x := by rw [h]; exact P.upper_affords x
  lower_affords := P.lower_affords
  field_inclusion := by
    change characterField ψ.character ≤ P.alpha.field
    rw [h]
    exact P.field_inclusion
  scalarCharacter := P.scalarCharacter
  upper_scalar := P.upper_scalar
  lower_scalar := P.lower_scalar
  coefficient_returns := P.coefficient_returns

@[simp] theorem withNormalCharacter_upper (ψ : OrdinaryIrreducibleCharacter N)
    (h : ψ.character = θ.character) : (P.withNormalCharacter ψ h).upper = P.upper := rfl

@[simp] theorem withNormalCharacter_lower (ψ : OrdinaryIrreducibleCharacter N)
    (h : ψ.character = θ.character) : (P.withNormalCharacter ψ h).lower = P.lower := rfl

@[simp] theorem withNormalCharacter_alpha (ψ : OrdinaryIrreducibleCharacter N)
    (h : ψ.character = θ.character) : (P.withNormalCharacter ψ h).alpha = P.alpha := rfl

@[simp] theorem withNormalCharacter_scalarCharacter (ψ : OrdinaryIrreducibleCharacter N)
    (h : ψ.character = θ.character) :
    (P.withNormalCharacter ψ h).scalarCharacter = P.scalarCharacter := rfl

/-- The existing coefficient trace identifies the prescribed pulled-back character. -/
def withPrescribedNormal {T : Type*} [Group T]
    (ψ : OrdinaryIrreducibleCharacter T) (e : N ≃* T)
    (h : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x)) :
    CyclotomicMatchedPairData N H (ψ.pullbackOfEquiv e) A :=
  P.withNormalCharacter (ψ.pullbackOfEquiv e)
    (funext (fun x => (h x).symm.trans (P.upper_affords x)))

@[simp] theorem withPrescribedNormal_upper {T : Type*} [Group T]
    (ψ : OrdinaryIrreducibleCharacter T) (e : N ≃* T)
    (h : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x)) :
    (P.withPrescribedNormal ψ e h).upper = P.upper := rfl

theorem field_eq_of_prescribed_upper_trace {T : Type*} [Group T]
    (ψ : OrdinaryIrreducibleCharacter T) (e : N ≃* T)
    (h : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x)) :
    θ.field = ψ.field :=
  θ.field_eq_of_equiv_trace ψ e (fun x => (P.upper_affords x).symm.trans (h x))

theorem conductor_eq_of_prescribed_upper_trace {T : Type*} [Group T]
    (ψ : OrdinaryIrreducibleCharacter T) (e : N ≃* T)
    (h : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x)) :
    characterConductor θ.character = characterConductor ψ.character :=
  congrArg conductor (P.field_eq_of_prescribed_upper_trace ψ e h)

end CyclotomicMatchedPairData
end Feit
