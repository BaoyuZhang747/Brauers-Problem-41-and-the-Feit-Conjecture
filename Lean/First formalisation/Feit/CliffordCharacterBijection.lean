import Feit.CliffordParameterCoordinates
import Feit.CharacterTypes
import Feit.OrdinaryRealization

/-!
# Projective Clifford parametrisation on actual irreducible characters

The domain is the quotient of actual finite-coordinate irreducible inverse-factor
parameters by actual intertwining linear equivalence. The codomain is the existing
`IrrAbove` type of ordinary trace functions with nonzero normal character pairing.
Injectivity follows from Hom recovery; surjectivity constructs the parameter from
each character's realization and then chooses a basis of the genuine Hom space.
-/

noncomputable section

namespace Feit.CliffordHom

variable {G E : Type*} [Group G] [Finite G]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N E}
  [Representation.IsIrreducible ρ] (P : Extension N ρ)

/-- Actual finite-coordinate projective irreducibles, before forgetting realization. -/
structure ParameterRealization where
  dimension : ℕ
  parameter : InverseParameter P (Fin dimension → ℂ)
  irreducible : IsProjectivelyIrreducible parameter.operators

namespace ParameterRealization
variable {P}

/-- The ordinary trace character afforded by the actual tensor representation. -/
def ordinary (B : ParameterRealization P) : OrdinaryIrreducibleCharacter G := by
  letI := B.parameter.tensorRepresentation_irreducible B.irreducible
  exact ordinaryRealization B.parameter.tensorRepresentation

theorem ordinary_character (B : ParameterRealization P) :
    B.ordinary.character = B.parameter.tensorRepresentation.character := by
  letI := B.parameter.tensorRepresentation_irreducible B.irreducible
  exact ordinaryRealization_character B.parameter.tensorRepresentation

/-- The normal irreducible trace afforded by rho. -/
def normalCharacter : Irr N := Irr.ofOrdinary (ordinaryRealization ρ)

theorem normalCharacter_coe :
    (normalCharacter (ρ := ρ) : N → ℂ) = ρ.character :=
  ordinaryRealization_character ρ

/-- Each irreducible parameter gives a genuine ordinary character lying above rho. -/
def toIrrAbove (B : ParameterRealization P) :
    IrrAbove N.subtype (normalCharacter (ρ := ρ)) := by
  letI := B.parameter.tensorRepresentation_irreducible B.irreducible
  letI : Nontrivial (Fin B.dimension → ℂ) := B.irreducible.1
  refine ⟨Irr.ofOrdinary B.ordinary, ?_⟩
  apply (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations N.subtype
    (normalCharacter (ρ := ρ)) (Irr.ofOrdinary B.ordinary)
    ρ B.parameter.tensorRepresentation (normalCharacter_coe (ρ := ρ)).symm
    B.ordinary_character.symm).mpr
  exact B.parameter.tensor_liesAbove

@[simp] theorem toIrrAbove_apply (B : ParameterRealization P) (g : G) :
    B.toIrrAbove.val g = B.parameter.tensorRepresentation.character g :=
  congrFun B.ordinary_character g

/-- The relation forgets only the chosen basis, by actual intertwining equivalence. -/
def equivalent (B C : ParameterRealization P) : Prop := B.parameter.Equivalent C.parameter

theorem equivalent_iff_toIrrAbove_eq (B C : ParameterRealization P) :
    B.equivalent C ↔ B.toIrrAbove = C.toIrrAbove := by
  rw [equivalent, B.parameter.equivalent_iff_character_eq C.parameter B.irreducible C.irreducible]
  constructor
  · intro h
    apply IrrAbove.ext
    intro g
    simpa only [toIrrAbove_apply] using congrFun h g
  · intro h
    funext g
    exact (B.toIrrAbove_apply g).symm.trans
      ((congrArg (fun c : IrrAbove N.subtype (normalCharacter (ρ := ρ)) => c.val g) h).trans
        (C.toIrrAbove_apply g))

/-- Equivalence laws are consequences of the proved trace detection theorem. -/
def setoid : Setoid (ParameterRealization P) where
  r := equivalent
  iseqv :=
    { refl := fun B => (equivalent_iff_toIrrAbove_eq B B).mpr rfl
      symm := fun h => (equivalent_iff_toIrrAbove_eq _ _).mpr
        ((equivalent_iff_toIrrAbove_eq _ _).mp h).symm
      trans := fun h k => (equivalent_iff_toIrrAbove_eq _ _).mpr
        (((equivalent_iff_toIrrAbove_eq _ _).mp h).trans
          ((equivalent_iff_toIrrAbove_eq _ _).mp k)) }

/-- Every actual character above rho is obtained by recovering Hom and choosing its basis. -/
theorem toIrrAbove_surjective : Function.Surjective (toIrrAbove (P := P)) := by
  intro χ
  let σ := χ.val.realization.representation
  letI : Representation.IsIrreducible σ := χ.val.realization.irreducible
  have hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0 :=
    (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations N.subtype
      (normalCharacter (ρ := ρ)) χ.val ρ σ
      (normalCharacter_coe (ρ := ρ)).symm χ.val.realization_character).mp χ.property
  let B := P.recoveredParameter σ
  have hB : IsProjectivelyIrreducible B.operators := P.recoveredParameter_irreducible σ hAbove
  let C : ParameterRealization P :=
    { dimension := Module.finrank ℂ (Extension.Multiplicity (ρ := ρ) σ)
      parameter := B.coordinates
      irreducible := B.coordinates_irreducible hB }
  refine ⟨C, ?_⟩
  have hchar :=
    (B.equivalent_iff_character_eq C.parameter hB C.irreducible).mp B.equivalent_coordinates
  apply IrrAbove.ext
  intro g
  rw [toIrrAbove_apply, ← congrFun hchar g, P.recovered_character σ hAbove]
  exact congrFun χ.val.realization_character g

end ParameterRealization

/-- Actual projective equivalence classes, not postulated correspondence data. -/
def ProjectiveIrr := Quotient (ParameterRealization.setoid (P := P))

namespace ProjectiveIrr
variable {P}

def toIrrAbove : ProjectiveIrr P →
    IrrAbove N.subtype (ParameterRealization.normalCharacter (ρ := ρ)) :=
  Quotient.lift ParameterRealization.toIrrAbove
    (fun B C h => (ParameterRealization.equivalent_iff_toIrrAbove_eq B C).mp h)

theorem toIrrAbove_injective : Function.Injective (toIrrAbove (P := P)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro B C h
  exact Quotient.sound ((ParameterRealization.equivalent_iff_toIrrAbove_eq B C).mpr h)

theorem toIrrAbove_surjective : Function.Surjective (toIrrAbove (P := P)) := by
  intro χ
  obtain ⟨B, hB⟩ := ParameterRealization.toIrrAbove_surjective (P := P) χ
  exact ⟨Quotient.mk _ B, hB⟩

/-- The constructed Clifford bijection onto actual ordinary irreducible characters above rho. -/
def characterEquiv : ProjectiveIrr P ≃
    IrrAbove N.subtype (ParameterRealization.normalCharacter (ρ := ρ)) :=
  Equiv.ofBijective toIrrAbove ⟨toIrrAbove_injective, toIrrAbove_surjective⟩

@[simp] theorem characterEquiv_mk (B : ParameterRealization P) :
    characterEquiv (P := P) (Quotient.mk _ B) = B.toIrrAbove := rfl

end ProjectiveIrr
end Feit.CliffordHom
