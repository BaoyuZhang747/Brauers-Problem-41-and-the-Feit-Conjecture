import Feit.B3LinearOriginalSignFieldExactR49

/-! Rational field and surjective original-cover transport for the SAME
selected sign. The actual raw upper source constructs X; its literal restriction
bounds the sign field. The rational case is equality. These complement the
actual quadratic lower-bound theorem without assuming a field outcome. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSignFieldBoundsR49
open Representation B3LinearOriginalInducedResponseR48
open B3LinearOriginalShapeSourceR48 B3LinearOriginalUpperSourceR48
open B3LinearOriginalRationalSignMatchedR48 CyclicAutomorphismAmbient

variable {G A n Tab AK nK TabK : Type*} [Group G] [Fintype G]
  [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
local instance wholeAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance wholeModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
variable (p : IntertwiningMap (original B beta) (original B beta)) (hp : IsIdempotentElem p)
local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule :=
  Submodule.module p.range.toSubmodule
variable (shape : Fin 3) (q : ℂ)
  (S : RawShape (A:=A) (n:=n) (Tab:=Tab) p.range.toRepresentation shape q) (sign : Bool)
  (K : IntermediateField ℚ ℂ) [Ring AK] [Algebra K AK]
  [Fintype nK] [DecidableEq nK] (phi : MulAut G)
  (U : RawUpperSource (A:=AK) (n:=nK) (Tab:=TabK) B beta hbeta K p hp (S.localProjector sign) phi)

include U in
theorem original_sign_field_le :
    (signCharacter B beta p hp shape q S sign).field≤K := by
  obtain ⟨X,hfield,hX⟩ := exists_upper_from_shape B beta hbeta K p hp phi shape q S sign U
  have he : (signCharacter B beta p hp shape q S sign).character=
      X.character ∘ (SemidirectProduct.inl : G →* Ambient phi) := by
    funext g
    exact (signCharacter_value B beta p hp shape q S sign g).trans (hX g).symm
  change characterField (signCharacter B beta p hp shape q S sign).character≤K
  rw [he]
  exact (characterField_comp_le X.character (SemidirectProduct.inl : G →* Ambient phi)).trans hfield

include U in
theorem original_sign_field_rational (hK : K=⊥) :
    (signCharacter B beta p hp shape q S sign).field=⊥ := by
  apply le_antisymm _ bot_le
  rw [←hK]
  exact original_sign_field_le B beta hbeta p hp shape q S sign K phi U

variable {N : Type*} [Group N] (project : N →* G) (hsurj : Function.Surjective project)

theorem original_inflated_sign_field :
    ((signCharacter B beta p hp shape q S sign).pullback project hsurj).field=
      (signCharacter B beta p hp shape q S sign).field :=
  (signCharacter B beta p hp shape q S sign).pullback_field project hsurj

set_option pp.maxSteps 20000 in
#check original_sign_field_le
set_option pp.maxSteps 20000 in
#check original_sign_field_rational
set_option pp.maxSteps 20000 in
#check original_inflated_sign_field
end Feit.B3LinearOriginalSignFieldBoundsR49
