import Feit.CentralInflationTransportR34
import Feit.CharacterTransport

/-! The original proper parabolic and lower character on the SAME cover.
The subgroup is literally the inverse image of the original H-intersection.
Surjectivity constructs its projection and preserves the rational character.
The original H-extension transports to its actual image in Aut(N), with the
same inner trace. The identification of this original subgroup as parabolic
is the precise geometric source dictionary, not a new classification claim. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalParabolicCoverWitnessR46
open CentralInflationTransportR34

variable {A N : Type} [Group A] [Group N]
  (S H : Subgroup A) (pi : N →* S)

def parabolic : Subgroup N := H.comap (S.subtype.comp pi)

/-- The original cover map, restricted to its literal parabolic preimage. -/
def projection : parabolic S H pi →* (S ⊓ H : Subgroup A) where
  toFun n := ⟨(pi n : A), (pi n).property, n.property⟩
  map_one' := by
    apply Subtype.ext
    change (pi (1 : N) : A) = (1 : A)
    exact congrArg (fun s : S => (s : A)) pi.map_one
  map_mul' x y := by
    apply Subtype.ext
    change (pi ((x : N) * (y : N)) : A) = (pi (x : N) : A) * (pi (y : N) : A)
    exact congrArg (fun s : S => (s : A)) (pi.map_mul (x : N) (y : N))

theorem projection_surjective (hpi : Function.Surjective pi) :
    Function.Surjective (projection S H pi) := by
  intro m
  obtain ⟨n,hn⟩ := hpi ⟨(m : A),m.property.1⟩
  have hnP : n ∈ parabolic S H pi := by
    change (pi n : A) ∈ H
    rw [hn]
    exact m.property.2
  refine ⟨⟨n,hnP⟩,?_⟩
  apply Subtype.ext
  change (pi n : A) = (m : A)
  exact congrArg (fun s : S => (s : A)) hn

theorem parabolic_proper (hpi : Function.Surjective pi)
    (hproper : S ⊓ H < S) : parabolic S H pi < ⊤ := by
  apply lt_of_le_of_ne le_top
  intro he
  have hSH : S ≤ H := by
    intro x hx
    obtain ⟨n,hn⟩ := hpi ⟨x,hx⟩
    have hnP : n ∈ parabolic S H pi := by rw [he]; trivial
    change (pi n : A) ∈ H at hnP
    simpa only [hn] using hnP
  exact hproper.ne (inf_eq_left.mpr hSH)

def coverLower (hpi : Function.Surjective pi) (Y : Irr H)
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H)))) :
    OrdinaryIrreducibleCharacter (parabolic S H pi) :=
  (originalLower S H Y hY).pullback (projection S H pi)
    (projection_surjective S H pi hpi)

theorem coverLower_field (hpi : Function.Surjective pi) (Y : Irr H)
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H)))) :
    (coverLower S H pi hpi Y hY).field = (originalLower S H Y hY).field :=
  (originalLower S H Y hY).pullback_field (projection S H pi)
    (projection_surjective S H pi hpi)

theorem coverLower_character (hpi : Function.Surjective pi) (Y : Irr H)
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))))
    (n : parabolic S H pi) :
    (coverLower S H pi hpi Y hY).character n = Y ⟨(pi n : A),n.property⟩ := by
  change Y.realization.character ⟨(pi n : A),n.property⟩ = _
  exact congrFun Y.realization_character _

/-- Rationality is inherited from the already constructed original lower,
and properness is proved using the same surjective cover map. -/
theorem original_rational_parabolic_lower (hpi : Function.Surjective pi)
    (hproper : S ⊓ H < S) (Y : Irr H)
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))))
    (hQ : (originalLower S H Y hY).field = ⊥) :
    parabolic S H pi < ⊤ ∧
      (coverLower S H pi hpi Y hY).field = ⊥ ∧
      ∀ n : parabolic S H pi,
        (coverLower S H pi hpi Y hY).character n = Y ⟨(pi n : A),n.property⟩ :=
  ⟨parabolic_proper S H pi hpi hproper,
    (coverLower_field S H pi hpi Y hY).trans hQ,
    coverLower_character S H pi hpi Y hY⟩

variable (e : A ≃* MulAut N)
  (hinner : ∀ n : N, e (pi n : A) = MulAut.conj n)

def lowerActor : Subgroup (MulAut N) := H.map e.toMonoidHom

include hinner in
theorem inner_mem_lowerActor (n : parabolic S H pi) :
    MulAut.conj (n : N) ∈ lowerActor H e := by
  rw [← hinner (n : N)]
  exact Subgroup.mem_map.mpr ⟨(pi n : A),n.property,rfl⟩

/-- The same H-extension on its actual image in the full automorphism group. -/
def actorExtension (Y : OrdinaryIrreducibleCharacter H) :
    OrdinaryIrreducibleCharacter (lowerActor H e) :=
  Y.pullback (e.subgroupMap H).symm.toMonoidHom (e.subgroupMap H).symm.surjective

theorem actorExtension_field (Y : OrdinaryIrreducibleCharacter H) :
    (actorExtension H e Y).field = Y.field :=
  Y.pullback_field (e.subgroupMap H).symm.toMonoidHom (e.subgroupMap H).symm.surjective

/-- Its restriction along inner conjugation affords exactly the rational
lower character on the original parabolic preimage; no replacement Y is chosen. -/
theorem actorExtension_inner_character (hpi : Function.Surjective pi)
    (Y : OrdinaryIrreducibleCharacter H)
    (hY : Representation.IsIrreducible ((Irr.ofOrdinary Y).realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))))
    (n : parabolic S H pi) :
    (actorExtension H e Y).character
      ⟨MulAut.conj (n : N),inner_mem_lowerActor S H pi e hinner n⟩ =
      (coverLower S H pi hpi (Irr.ofOrdinary Y) hY).character n := by
  have he : (e.subgroupMap H) ⟨(pi n : A),n.property⟩ =
      ⟨MulAut.conj (n : N),inner_mem_lowerActor S H pi e hinner n⟩ := by
    apply Subtype.ext
    exact hinner (n : N)
  have heinv := congrArg (e.subgroupMap H).symm he
  rw [MulEquiv.symm_apply_apply] at heinv
  change Y.character ((e.subgroupMap H).symm
    ⟨MulAut.conj (n : N),inner_mem_lowerActor S H pi e hinner n⟩) = _
  rw [← heinv,coverLower_character]
  rfl

end Feit.E6OriginalParabolicCoverWitnessR46
