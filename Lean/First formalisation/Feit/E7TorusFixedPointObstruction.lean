import Feit.E7CharacterTorusLifting
import Feit.E7CharacterTorusNaturality

/-! The obstruction to a fixed lift for the actual character-lattice torus
morphism. A field endomorphism fixes its two-point kernel. Over an algebraically
closed field every target point has a proved lift; the difference F(z)-z for
a fixed target is independent of that lift. Its vanishing is exactly the
existence of a fixed lift. This is an explicit torus construction, not an
assumed algebraic E7 isogeny or a group-level cohomology comparison. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable {K : Type*} [Field K]

def characterFixedPoints (f : K →+* K) (X : Type*) [AddCommGroup X] :
    AddSubgroup (X →+ Additive Kˣ) where
  carrier := {t | fieldPointMap f t = t}
  zero_mem' := map_zero _
  add_mem' hs ht := by
    change fieldPointMap f (_ + _) = _ + _
    rw [map_add, hs, ht]
  neg_mem' ht := by
    change fieldPointMap f (-_) = -_
    exact (map_neg (fieldPointMap f) _).trans (congrArg Neg.neg ht)

def fixedCharacterPointMap (f : K →+* K) :
    characterFixedPoints f ACharacter →+ characterFixedPoints f ECharacter where
  toFun t := ⟨characterPointMap t.1, by
    change fieldPointMap f (characterPointMap t.1) = characterPointMap t.1
    rw [← characterPointMap_natural, t.2]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' s t := by apply Subtype.ext; exact map_add _ _ _

theorem fieldPointMap_sign (f : K →+* K) :
    fieldPointMap f (signCharacterPoint K) = signCharacterPoint K := by
  apply AddMonoidHom.ext
  intro x
  change (Units.map f.toMonoidHom).toAdditive
    (x halfRepresentative • Additive.ofMul (-1 : Kˣ)) =
      x halfRepresentative • Additive.ofMul (-1 : Kˣ)
  rw [map_zsmul]
  congr 1
  apply Additive.toMul.injective
  apply Units.ext
  change f (-1) = -1
  simp

theorem fieldPointMap_kernel_fixed (f : K →+* K) (z : ACharacterTorus K)
    (hz : characterPointMap z = 0) : fieldPointMap f z = z := by
  rcases (field_point_kernel_iff z).mp hz with rfl | rfl
  · exact map_zero _
  · exact fieldPointMap_sign f

/-- Additive notation for the pointwise unit quotient F(z)/z. -/
def fieldLiftDifference (f : K →+* K) : ACharacterTorus K →+ ACharacterTorus K :=
  fieldPointMap f - AddMonoidHom.id _

@[simp] theorem fieldLiftDifference_apply (f : K →+* K) (z : ACharacterTorus K) :
    fieldLiftDifference f z = fieldPointMap f z - z := rfl

theorem fieldLiftDifference_in_kernel (f : K →+* K) (z : ACharacterTorus K)
    (hz : fieldPointMap f (characterPointMap z) = characterPointMap z) :
    characterPointMap (fieldLiftDifference f z) = 0 := by
  rw [fieldLiftDifference_apply, map_sub, characterPointMap_natural, hz, sub_self]

theorem fieldLiftDifference_independent (f : K →+* K) (z w : ACharacterTorus K)
    (h : characterPointMap z = characterPointMap w) :
    fieldLiftDifference f z = fieldLiftDifference f w := by
  have hk : characterPointMap (z - w) = 0 := by rw [map_sub, h, sub_self]
  have hf := fieldPointMap_kernel_fixed f (z - w) hk
  rw [map_sub (fieldPointMap f) z w] at hf
  change fieldPointMap f z - z = fieldPointMap f w - w
  calc
    fieldPointMap f z - z = (fieldPointMap f z - fieldPointMap f w) +
        (fieldPointMap f w - w) - (z - w) := by abel
    _ = fieldPointMap f w - w := by rw [hf]; abel

variable [IsAlgClosed K]

def chosenCharacterLift (t : ECharacterTorus K) : ACharacterTorus K :=
  (algClosed_characterPointMap_surjective t).choose

@[simp] theorem chosenCharacterLift_spec (t : ECharacterTorus K) :
    characterPointMap (chosenCharacterLift t) = t :=
  (algClosed_characterPointMap_surjective t).choose_spec

def fixedPointObstructionValue (f : K →+* K) (t : characterFixedPoints f ECharacter) :
    (characterPointMap (A := Additive Kˣ)).ker :=
  ⟨fieldLiftDifference f (chosenCharacterLift t.1),
    fieldLiftDifference_in_kernel f _ (by rw [chosenCharacterLift_spec]; exact t.2)⟩

theorem fixedPointObstructionValue_eq (f : K →+* K)
    (t : characterFixedPoints f ECharacter) (z : ACharacterTorus K)
    (hz : characterPointMap z = t.1) :
    (fixedPointObstructionValue f t).1 = fieldLiftDifference f z :=
  fieldLiftDifference_independent f _ z ((chosenCharacterLift_spec t.1).trans hz.symm)

/-- The actual homomorphism to the sign kernel, defined through proved lifts.
The preceding theorem states its independence of the choice of lift. -/
def fixedPointObstruction (f : K →+* K) :
    characterFixedPoints f ECharacter →+ (characterPointMap (A := Additive Kˣ)).ker where
  toFun := fixedPointObstructionValue f
  map_zero' := by
    apply Subtype.ext
    rw [fixedPointObstructionValue_eq f 0 0 (map_zero _), map_zero]
    rfl
  map_add' s t := by
    apply Subtype.ext
    rw [fixedPointObstructionValue_eq f (s + t)
      (chosenCharacterLift s.1 + chosenCharacterLift t.1) (by
        rw [map_add, chosenCharacterLift_spec, chosenCharacterLift_spec]
        rfl), map_add]
    rfl

theorem fixedPointObstruction_eq_difference (f : K →+* K)
    (t : characterFixedPoints f ECharacter) (z : ACharacterTorus K)
    (hz : characterPointMap z = t.1) :
    (fixedPointObstruction f t).1 = fieldPointMap f z - z :=
  fixedPointObstructionValue_eq f t z hz

theorem fixedPointObstruction_zero_iff (f : K →+* K)
    (t : characterFixedPoints f ECharacter) :
    fixedPointObstruction f t = 0 ↔
      ∃ z : ACharacterTorus K, characterPointMap z = t.1 ∧ fieldPointMap f z = z := by
  constructor
  · intro h
    refine ⟨chosenCharacterLift t.1, chosenCharacterLift_spec t.1, ?_⟩
    have hv := congrArg Subtype.val h
    exact sub_eq_zero.mp hv
  · rintro ⟨z, hz, hf⟩
    apply Subtype.ext
    rw [fixedPointObstruction_eq_difference f t z hz, hf]
    change z - z = 0
    exact sub_self z

theorem fixedPointObstruction_kernel (f : K →+* K) :
    (fixedPointObstruction f).ker = (fixedCharacterPointMap f).range := by
  ext t
  constructor
  · intro ht
    obtain ⟨z, hz, hf⟩ := (fixedPointObstruction_zero_iff f t).mp ht
    exact ⟨⟨z, hf⟩, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    exact (fixedPointObstruction_zero_iff f _).mpr ⟨z.1, rfl, z.2⟩

end Feit.E7CoordinateLattice
