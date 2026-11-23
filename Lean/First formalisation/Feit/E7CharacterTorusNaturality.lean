import Feit.E7RootAnnihilatorPreimage

/-! Naturality of the actual integer-character torus maps and their literal
diagonal SL8 realization under field ring homomorphisms. The root-character
annihilator is preserved and reflected. No E7 algebraic-group morphism is
postulated. -/

noncomputable section
namespace Feit.E7CoordinateLattice

variable {X : Type*} [AddCommGroup X]
variable {K L : Type*} [Field K] [Field L]

/-- Postcompose actual character evaluations with the induced map on units. -/
def fieldPointMap (f : K →+* L) :
    (X →+ Additive Kˣ) →+ (X →+ Additive Lˣ) where
  toFun t := (Units.map f.toMonoidHom).toAdditive.comp t
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    exact map_zero (Units.map f.toMonoidHom).toAdditive
  map_add' s t := by
    apply AddMonoidHom.ext
    intro x
    exact map_add (Units.map f.toMonoidHom).toAdditive (s x) (t x)

@[simp] theorem fieldPointMap_apply (f : K →+* L)
    (t : X →+ Additive Kˣ) (x : X) :
    (fieldPointMap f t x).toMul = Units.map f.toMonoidHom (t x).toMul := rfl

theorem fieldPointMap_injective (f : K →+* L) :
    Function.Injective (fieldPointMap (X := X) f) := by
  intro s t h
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  apply f.injective
  exact congrArg (fun p : X →+ Additive Lˣ => ((p x).toMul : L)) h

theorem characterPointMap_natural (f : K →+* L) (t : ACharacterTorus K) :
    characterPointMap (fieldPointMap f t) = fieldPointMap f (characterPointMap t) := rfl

/-- The actual matrix entry map restricted to the literal diagonal subgroup. -/
def diagonalFieldMap (f : K →+* L) : diagonalSL K →* diagonalSL L where
  toFun g := ⟨Matrix.SpecialLinearGroup.map f g.1, by
    apply (mem_diagonalSL_iff L _).mpr
    intro i j hij
    change f (g.1 i j) = 0
    rw [(mem_diagonalSL_iff K g.1).mp g.2 i j hij, map_zero]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' _ _ := by apply Subtype.ext; exact map_mul _ _ _

@[simp] theorem diagonalFieldMap_entry (f : K →+* L) (g : diagonalSL K)
    (i j : Fin 8) : (diagonalFieldMap f g).1 i j = f (g.1 i j) := rfl

theorem characterDiagonalEquiv_natural (f : K →+* L)
    (t : Multiplicative (ACharacterTorus K)) :
    diagonalFieldMap f (characterDiagonalEquiv K t) =
      characterDiagonalEquiv L (Multiplicative.ofAdd (fieldPointMap f t.toAdd)) := by
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change f (Matrix.diagonal (fun k => ((t.toAdd (coordinateCharacter k)).toMul : K)) i j) =
    Matrix.diagonal (fun k =>
      (((fieldPointMap f t.toAdd) (coordinateCharacter k)).toMul : L)) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, fieldPointMap_apply, Units.coe_map]
    rfl
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem characterDiagonalEquiv_symm_natural (f : K →+* L) (g : diagonalSL K) :
    (characterDiagonalEquiv L).symm (diagonalFieldMap f g) =
      Multiplicative.ofAdd (fieldPointMap f ((characterDiagonalEquiv K).symm g).toAdd) := by
  apply (characterDiagonalEquiv L).injective
  rw [MulEquiv.apply_symm_apply]
  have h := characterDiagonalEquiv_natural f ((characterDiagonalEquiv K).symm g)
  simpa only [MulEquiv.apply_symm_apply] using h

theorem diagonalCharacterMap_natural (f : K →+* L) (g : diagonalSL K) :
    diagonalCharacterMap L (diagonalFieldMap f g) =
      Multiplicative.ofAdd (fieldPointMap f (diagonalCharacterMap K g).toAdd) := by
  change Multiplicative.ofAdd (characterPointMap
    ((characterDiagonalEquiv L).symm (diagonalFieldMap f g)).toAdd) = _
  rw [characterDiagonalEquiv_symm_natural]
  exact congrArg Multiplicative.ofAdd (characterPointMap_natural f _)

theorem rootAnnihilator_fieldMap_iff (f : K →+* L)
    (t : Multiplicative (ECharacterTorus K)) :
    Multiplicative.ofAdd (fieldPointMap f t.toAdd) ∈ e7RootAnnihilator L ↔
      t ∈ e7RootAnnihilator K := by
  constructor
  · intro h i
    apply Additive.toMul.injective
    apply Units.ext
    apply f.injective
    have hi := congrArg (fun a : Additive Lˣ => (a.toMul : L)) (h i)
    change f ((t.toAdd (simpleECharacter i)).toMul : K) = 1 at hi
    simpa only [toMul_zero, Units.val_one, map_one] using hi
  · intro h i
    change (Units.map f.toMonoidHom).toAdditive (t.toAdd (simpleECharacter i)) = 0
    rw [h i, map_zero]

theorem rootAnnihilator_preimage_natural (f : K →+* L) (g : diagonalSL K) :
    diagonalCharacterMap L (diagonalFieldMap f g) ∈ e7RootAnnihilator L ↔
      diagonalCharacterMap K g ∈ e7RootAnnihilator K := by
  rw [diagonalCharacterMap_natural]
  exact rootAnnihilator_fieldMap_iff f _

theorem kernel_preimage_natural (f : K →+* L) (g : diagonalSL K) :
    diagonalCharacterMap L (diagonalFieldMap f g) = 1 ↔
      diagonalCharacterMap K g = 1 := by
  rw [diagonalCharacterMap_natural]
  change fieldPointMap f (diagonalCharacterMap K g).toAdd = 0 ↔ _
  rw [← map_zero (fieldPointMap (X := ECharacter) f), (fieldPointMap_injective f).eq_iff]
  rfl

end Feit.E7CoordinateLattice
