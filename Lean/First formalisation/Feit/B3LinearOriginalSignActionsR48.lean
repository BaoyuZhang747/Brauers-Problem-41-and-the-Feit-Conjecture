import Feit.B3LinearOriginalRationalSignMatchedR48
import Feit.B3LinearOriginalSixStabilizersR48

/-! Field and diagonal actions on the SAME original sign character, and on
its literal inflation to Spin. Only the actual selected-block normalizers
and the primitive projection squares are supplied. The field invariance,
diagonal exclusion and full character stabilizer are derived outputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSignActionsR48
open Representation CyclicAutomorphismAmbient B3LinearOriginalInducedResponseR48
open B3LinearOriginalShapeSourceR48 B3LinearOriginalSixStabilizersR48
open B3LinearOriginalRationalSignMatchedR48 B3LinearOriginalGlobalSignRangesR48
open B3LinearOriginalCharacterActionsR47 B3LinearOriginalFieldRangesR46

variable {G N : Type*} [Group G] [Fintype G] [Group N] [Fintype N]
  {A n Tab : Type*} [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  (B : Subgroup G) (beta : B →* ℂˣ)

local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

variable (p : IntertwiningMap (original B beta) (original B beta))
  (hp : IsIdempotentElem p)
local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule :=
  Submodule.module p.range.toSubmodule

variable (shape : Fin 3) (q : ℂ)
  (S : RawShape (A:=A) (n:=n) (Tab:=Tab) p.range.toRepresentation shape q)
  (sign : Bool) (phi deltaG : MulAut G) (T : ActorSource S phi deltaG)

private theorem sign_character_local (g : G) :
    (signCharacter B beta p hp shape q S sign).character g =
      (S.localProjector sign).range.toRepresentation.character g :=
  (signCharacter_value B beta p hp shape q S sign g).trans
    (congrFun (originalRange_character (original B beta) p hp (S.localProjector sign)) g).symm

include T in
 theorem original_sign_actions :
    (∀ g, (signCharacter B beta p hp shape q S sign).character (phi g) =
      (signCharacter B beta p hp shape q S sign).character g) ∧
    (¬ ∀ g, (signCharacter B beta p hp shape q S sign).character (deltaG g) =
      (signCharacter B beta p hp shape q S sign).character g) := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hspan := B3LinearOriginalHLBridgeR46.corrected_span S.eta S.a S.b S.j
    S.D S.longest S.span
  have hfix : ∀ g, (S.localProjector sign).range.toRepresentation.character (phi g) =
      (S.localProjector sign).range.toRepresentation.character g :=
    literal_range_field_fixed p.range.toRepresentation (S.localProjector sign) T.Phi phi
      (original_commutant_fixed p.range.toRepresentation S.alpha T.Phi S.a S.b S.j
        T.PhiA T.PhiB T.PhiJ S.eta S.words hspan _) T.PhiCov
  have hnot : ¬ ∀ g, (S.localProjector sign).range.toRepresentation.character (deltaG g) =
      (S.localProjector sign).range.toRepresentation.character g := by
    cases sign
    · exact original_negative_character_not_diagonal_fixed p.range.toRepresentation
        S.alpha T.delta deltaG T.D T.DeltaCov T.DeltaConj S.a S.b S.j
        T.da T.db T.dj S.eta S.words S.i S.t S.t_nonzero S.normalized_square
        S.normalized_commutes S.normalized_span S.normalized_independent
    · exact original_positive_character_not_diagonal_fixed p.range.toRepresentation
        S.alpha T.delta deltaG T.D T.DeltaCov T.DeltaConj S.a S.b S.j
        T.da T.db T.dj S.eta S.words S.i S.t S.t_nonzero S.normalized_square
        S.normalized_commutes S.normalized_span S.normalized_independent
  constructor
  · intro g
    rw [sign_character_local, sign_character_local]
    exact hfix g
  · intro h
    apply hnot
    intro g
    rw [← sign_character_local B beta p hp shape q S sign (deltaG g),
      ← sign_character_local B beta p hp shape q S sign g]
    exact h g

variable (project : N →* G) (hproject : Function.Surjective project)
  (phiN deltaN : MulAut N)
  (hphi : ∀ x, project (phiN x) = phi (project x))
  (hdelta : ∀ x, project (deltaN x) = deltaG (project x))

include T hphi hdelta in
 theorem original_inflated_sign_actions :
    (∀ x, ((signCharacter B beta p hp shape q S sign).pullback project hproject).character (phiN x) =
      ((signCharacter B beta p hp shape q S sign).pullback project hproject).character x) ∧
    (¬ ∀ x, ((signCharacter B beta p hp shape q S sign).pullback project hproject).character (deltaN x) =
      ((signCharacter B beta p hp shape q S sign).pullback project hproject).character x) := by
  obtain ⟨hfix,hnot⟩ := original_sign_actions B beta p hp shape q S sign phi deltaG T
  constructor
  · intro x
    change (signCharacter B beta p hp shape q S sign).character (project (phiN x)) = _
    rw [hphi]
    exact hfix (project x)
  · intro h
    apply hnot
    intro g
    obtain ⟨x,rfl⟩ := hproject g
    have hx := h x
    change (signCharacter B beta p hp shape q S sign).character (project (deltaN x)) = _ at hx
    rwa [hdelta] at hx

include T hphi hdelta in
 theorem original_inflated_full_stabilizer
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiN deltaN) :
    characterStabilizer (Irr.ofOrdinary
      ((signCharacter B beta p hp shape q S sign).pullback project hproject)) =
      (CyclicLiftSourceTransportR14.action phiN).range := by
  obtain ⟨hfix,hnot⟩ := original_inflated_sign_actions B beta p hp shape q S sign
    phi deltaG T project hproject phiN deltaN hphi hdelta
  exact B3PairedStabilizerR44.stabilizer_eq_action_range phiN deltaN _ hform hfix hnot

end Feit.B3LinearOriginalSignActionsR48
