import Feit.E7CharacterTorusKernel
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Explicit lifting of the actual character-lattice torus morphism. The
index-two character inclusion presents a lift by one square-root equation.
Algebraic closedness supplies that root, rather than assuming surjectivity
of an algebraic-group isogeny. No algebraic E7 group is constructed here. -/

noncomputable section
namespace Feit.E7CoordinateLattice

/-- Remove the distinguished coordinate contribution, leaving an even character. -/
def evenCharacterPart (f : ACharacter) : ACharacter :=
  f - f halfRepresentative • coordinateCharacter 0

theorem evenCharacterPart_parity (f : ACharacter) :
    characterParity (evenCharacterPart f) = 0 := by
  have h := adjusted_character_in_range f
  rw [character_range_eq_kernel] at h
  exact h

def evenCharacterLift : ACharacter →+ ECharacter where
  toFun f := extendCharacter (evenCharacterPart f) (evenCharacterPart_parity f)
  map_zero' := by
    apply characterRestriction_injective
    simp [evenCharacterPart]
  map_add' f g := by
    apply characterRestriction_injective
    simp [evenCharacterPart, add_smul]
    abel

@[simp] theorem restriction_evenCharacterLift (f : ACharacter) :
    characterRestriction (evenCharacterLift f) = evenCharacterPart f :=
  restrict_extendCharacter (evenCharacterPart f) (evenCharacterPart_parity f)

/-- The genuine E7 character whose restriction is twice coordinate zero. -/
def squareRelationCharacter : ECharacter :=
  extendCharacter ((2 : ℤ) • coordinateCharacter 0)
    (by
      have h := twice_coordinate_in_range
      rw [character_range_eq_kernel] at h
      exact h)

@[simp] theorem restriction_squareRelationCharacter :
    characterRestriction squareRelationCharacter = (2 : ℤ) • coordinateCharacter 0 :=
  restrict_extendCharacter _ _

theorem restriction_halfRepresentative (g : ECharacter) :
    characterRestriction g halfRepresentative = 2 * g halfRoot := by
  rw [characterRestriction_apply, inclusion_halfRepresentative, map_smul]
  rfl

theorem evenCharacterLift_restriction (g : ECharacter) :
    evenCharacterLift (characterRestriction g) =
      g - g halfRoot • squareRelationCharacter := by
  apply characterRestriction_injective
  simp only [restriction_evenCharacterLift, evenCharacterPart, map_sub,
    map_smul, restriction_squareRelationCharacter, restriction_halfRepresentative]
  rw [smul_smul, mul_comm (g halfRoot) 2]

variable {A : Type*} [AddCommGroup A]

/-- Lift formula for an arbitrary abelian coefficient group, subject only to
the explicit doubling equation on the chosen value of coordinate zero. -/
def characterPointLift (s : ECharacter →+ A) (a : A) : ACharacter →+ A where
  toFun f := s (evenCharacterLift f) + f halfRepresentative • a
  map_zero' := by simp
  map_add' f g := by simp [add_zsmul]; abel

theorem characterPointLift_spec (s : ECharacter →+ A) (a : A)
    (ha : (2 : ℤ) • a = s squareRelationCharacter) :
    characterPointMap (characterPointLift s a) = s := by
  apply AddMonoidHom.ext
  intro g
  change s (evenCharacterLift (characterRestriction g)) +
    characterRestriction g halfRepresentative • a = s g
  rw [evenCharacterLift_restriction, map_sub, map_zsmul, restriction_halfRepresentative]
  rw [mul_comm (2 : ℤ), mul_zsmul, ha]
  exact sub_add_cancel _ _

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem algClosed_units_square_root (u : Kˣ) : ∃ v : Kˣ, v ^ 2 = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (show 0 < 2 by decide)
  have hn : z ≠ 0 := by
    intro h
    apply u.ne_zero
    simpa [h] using hz.symm
  refine ⟨Units.mk0 z hn, ?_⟩
  apply Units.ext
  exact hz

theorem algClosed_characterPointMap_surjective :
    Function.Surjective (characterPointMap (A := Additive Kˣ)) := by
  intro s
  obtain ⟨u, hu⟩ := algClosed_units_square_root (s squareRelationCharacter).toMul
  refine ⟨characterPointLift s (Additive.ofMul u), characterPointLift_spec s _ ?_⟩
  apply Additive.toMul.injective
  simpa only [toMul_zsmul, toMul_ofMul, zpow_ofNat] using hu

end Feit.E7CoordinateLattice
