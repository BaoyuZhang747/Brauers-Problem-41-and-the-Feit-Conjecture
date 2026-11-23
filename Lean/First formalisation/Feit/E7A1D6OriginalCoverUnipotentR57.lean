import Feit.CharacterTypes
import Feit.CharacterTransport

/-! The SAME actual simply connected Levi supplies the unipotent pullback.
The input is the uniform unipotent-character consequence of GM2.3.15(b)
for one designated central algebraic map and its actual finite-point map.
It supplies no inhabitant for arbitrary abstract groups or character sets.
The full simply connected Levi is not replaced by its derived D4 subgroup.
An explicit finite-model equivalence and commuting map transport the source
character to the literal full cover preimage; no finite-point surjectivity
onto the adjoint target is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalCoverUnipotentR57

variable {SC A H : Type*} [Group SC] [Group A] [Group H]

/-- Uniform published pullback on the fixed actual unipotent set and map.
The connected reductive models, central algebraic surjection and Frobenius
square are mandatory original applicability obligations, not inferred here. -/
def UnipotentPullbackInput (q : SC →* A) (unipotent : Set (A → ℂ)) : Prop :=
  ∀ psi : Irr A, (psi : A → ℂ) ∈ unipotent →
    ∃ chi : Irr SC, ∀ x : SC, chi x = psi (q x)

/-- Construct the character on the SAME full cover preimage by the actual
finite-model equivalence, retaining exactly the original quotient values. -/
theorem original_cover_character
    (q : SC →* A) (unipotent : Set (A → ℂ))
    (hsource : UnipotentPullbackInput q unipotent)
    (e : H ≃* SC) (pi : H →* A) (hmap : ∀ x : H, q (e x) = pi x)
    (psi : Irr A) (hpsi : (psi : A → ℂ) ∈ unipotent) :
    ∃ coverPsi : Irr H, ∀ x : H, psi (pi x) = coverPsi x := by
  obtain ⟨chi, hchi⟩ := hsource psi hpsi
  refine ⟨Irr.ofOrdinary (chi.realization.pullbackOfEquiv e), ?_⟩
  intro x
  change psi (pi x) = chi.realization.character (e x)
  rw [Irr.realization_character]
  exact (congrArg psi (hmap x)).symm.trans (hchi (e x)).symm

end Feit.E7A1D6OriginalCoverUnipotentR57
