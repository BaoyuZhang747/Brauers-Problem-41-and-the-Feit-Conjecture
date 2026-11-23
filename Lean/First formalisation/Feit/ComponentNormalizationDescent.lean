import Feit.WreathCoordinateAction
import Feit.ComponentTensorNormalization
import Feit.CharacterTransport

/-!
The final coordinate change in round-08 `red:components`: the normalized
product quotient is actually the original group, and its descended action
is the original automorphism action. Compatibility is proved from the
constructed universal-cover lifts, not supplied as a new hypothesis.
-/
noncomputable section
namespace Feit.ComponentWreathEmbedding
open Feit.PermutationWreathProduct Feit.UniversalProductCoordinates

universe u
variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Group N]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = productProjection C)

/-- The coordinate action is exactly the universal lift already constructed. -/
theorem coordinateAction_eq_lift (a : MulAut N) :
    coordinateAction (wreathHom C hna F φ hc hcompat a) =
      componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a := by
  apply MulEquiv.ext
  intro x
  funext j
  obtain ⟨i, rfl⟩ := (wreathHom C hna F φ hc hcompat a).right.surjective j
  rw [coordinateAction_coordinate]
  exact (lift_coordinate C hna F hF φ hc hcompat a x i).symm

include hF in
theorem coordinateAction_projection (a : MulAut N) (x : I → T) :
    F (coordinateAction (wreathHom C hna F φ hc hcompat a) x) = a (F x) := by
  rw [coordinateAction_eq_lift C hna F hF φ hc hcompat]
  exact componentAutomorphismLift_projection (fun _ : I => C) F hF φ hc hcompat a x

variable (A : Subgroup (MulAut N)) (u : I → MulAut T)
local notation "w" => MonoidHom.comp (wreathHom C hna F φ hc hcompat) A.subtype

include hF in
/-- Equivariance of the normalized cover is a consequence of the actual lift. -/
theorem normalized_cover_equivariant (a : A) (x : I → T) :
    normalizedCover F u (coordinateAction (normalizedHom w u a) x) =
      (a : MulAut N) (normalizedCover F u x) :=
  normalizedCover_equivariant F w A.subtype
    (fun a x => coordinateAction_projection C hna F hF φ hc hcompat a x) u a x

include hF in
/-- The new central kernel is preserved by the normalized action. -/
theorem normalized_kernel_preserved (a : A) (x : I → T)
    (hx : x ∈ (normalizedCover F u).ker) :
    coordinateAction (normalizedHom w u a) x ∈ (normalizedCover F u).ker :=
  normalizedCover_kernel_preserved F w A.subtype
    (fun a x => coordinateAction_projection C hna F hF φ hc hcompat a x) u a x hx

include hcompat in
omit [Finite S] [IsSimpleGroup S] in
/-- Centrality is inherited from the proved universal product cover. -/
theorem normalized_kernel_central :
    (normalizedCover F u).ker ≤ Subgroup.center (I → T) :=
  normalizedCover_kernel_central F
    ((productCover C).intermediate_cover_central_kernel F φ hcompat) u

/-- The quotient action is literally the normalized coordinate action on cosets. -/
theorem normalized_quotient_action_mk (a : A) (x : I → T) :
    normalizedQuotientAction F hF A.subtype u a
      (QuotientGroup.mk' (normalizedCover F u).ker x) =
      QuotientGroup.mk' (normalizedCover F u).ker (coordinateAction (normalizedHom w u a) x) :=
  normalizedQuotientAction_mk F hF w A.subtype
    (fun a x => coordinateAction_projection C hna F hF φ hc hcompat a x) u a x

omit [Fintype I] [DecidableEq I] in
/-- After returning to the original N, the action image is exactly the prescribed A. -/
theorem normalized_quotient_action_image :
    (normalizedQuotientAction F hF A.subtype u).range.map
      (MulAut.congr (normalizedQuotientEquiv F hF u)).toMonoidHom = A := by
  rw [normalizedQuotientAction_range, Subgroup.range_subtype]

end Feit.ComponentWreathEmbedding

namespace Feit.PermutationWreathProduct
variable {T I N : Type*} [Group T] [Group N]
  (F : (I → T) →* N) (hF : Function.Surjective F) (u : I → MulAut T)

/-- The original cover quotient and the normalized cover quotient are
identified by the actual tuple of coordinate isomorphisms. -/
def normalizationQuotientChange :
    (I → T) ⧸ (normalizedCover F u).ker ≃* (I → T) ⧸ F.ker :=
  (normalizedQuotientEquiv F hF u).trans
    (QuotientGroup.quotientKerEquivOfSurjective F hF).symm

@[simp] theorem normalizationQuotientChange_mk (x : I → T) :
    normalizationQuotientChange F hF u (QuotientGroup.mk' (normalizedCover F u).ker x) =
      QuotientGroup.mk' F.ker (coordinateChange u x) := by
  apply (QuotientGroup.quotientKerEquivOfSurjective F hF).injective
  change (QuotientGroup.quotientKerEquivOfSurjective F hF)
    ((QuotientGroup.quotientKerEquivOfSurjective F hF).symm
      (normalizedQuotientEquiv F hF u (QuotientGroup.mk' (normalizedCover F u).ker x))) = _
  rw [MulEquiv.apply_symm_apply, normalizedQuotientEquiv_mk]
  rfl

/-- The prescribed original character, transported along the proved quotient isomorphism. -/
def normalizedQuotientCharacter (θ : OrdinaryIrreducibleCharacter N) :
    OrdinaryIrreducibleCharacter ((I → T) ⧸ (normalizedCover F u).ker) :=
  θ.pullbackOfEquiv (normalizedQuotientEquiv F hF u)

@[simp] theorem normalizedQuotientCharacter_mk (θ : OrdinaryIrreducibleCharacter N) (x : I → T) :
    (normalizedQuotientCharacter F hF u θ).character
      (QuotientGroup.mk' (normalizedCover F u).ker x) = θ.character (F (coordinateChange u x)) := rfl

@[simp] theorem normalizedQuotientCharacter_field (θ : OrdinaryIrreducibleCharacter N) :
    (normalizedQuotientCharacter F hF u θ).field = θ.field :=
  θ.pullback_field _ (normalizedQuotientEquiv F hF u).surjective

end Feit.PermutationWreathProduct
