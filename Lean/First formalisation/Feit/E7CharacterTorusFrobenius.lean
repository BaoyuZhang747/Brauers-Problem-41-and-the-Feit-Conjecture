import Feit.E7CharacterTorusNaturality
import Mathlib.Algebra.CharP.Frobenius

/-! Actual entrywise Frobenius compatibility for the checked lattice tori,
diagonal SL8 equivalence, sign kernel and root-annihilator pullback. This
does not construct Frobenius on an unimplemented algebraic E7 group. -/

noncomputable section
namespace Feit.E7CoordinateLattice

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def characterFrobenius {X : Type*} [AddCommGroup X] (n : ℕ) :
    (X →+ Additive Kˣ) →+ (X →+ Additive Kˣ) :=
  fieldPointMap (iterateFrobenius K p n)

def diagonalFrobenius (n : ℕ) : diagonalSL K →* diagonalSL K :=
  diagonalFieldMap (iterateFrobenius K p n)

theorem characterFrobenius_units {X : Type*} [AddCommGroup X] (n : ℕ)
    (t : X →+ Additive Kˣ) (x : X) :
    (characterFrobenius K p n t x).toMul = (t x).toMul ^ (p ^ n) := by
  apply Units.ext
  rfl

theorem diagonalFrobenius_entry (n : ℕ) (g : diagonalSL K) (i j : Fin 8) :
    (diagonalFrobenius K p n g).1 i j = (g.1 i j) ^ (p ^ n) := rfl

theorem characterPointMap_frobenius (n : ℕ) (t : ACharacterTorus K) :
    characterPointMap (characterFrobenius K p n t) =
      characterFrobenius K p n (characterPointMap t) :=
  characterPointMap_natural _ _

theorem characterDiagonalEquiv_frobenius (n : ℕ)
    (t : Multiplicative (ACharacterTorus K)) :
    diagonalFrobenius K p n (characterDiagonalEquiv K t) =
      characterDiagonalEquiv K (Multiplicative.ofAdd (characterFrobenius K p n t.toAdd)) :=
  characterDiagonalEquiv_natural _ _

theorem diagonalCharacterMap_frobenius (n : ℕ) (g : diagonalSL K) :
    diagonalCharacterMap K (diagonalFrobenius K p n g) =
      Multiplicative.ofAdd (characterFrobenius K p n (diagonalCharacterMap K g).toAdd) :=
  diagonalCharacterMap_natural _ _

theorem diagonalFrobenius_fixed_iff (n : ℕ) (g : diagonalSL K) :
    diagonalFrobenius K p n g = g ↔
      ∀ i j : Fin 8, (g.1 i j) ^ (p ^ n) = g.1 i j := by
  constructor
  · intro h i j
    exact congrArg (fun a : diagonalSL K => a.1 i j) h
  · intro h
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    exact h

theorem kernel_frobenius_iff (n : ℕ) (g : diagonalSL K) :
    diagonalCharacterMap K (diagonalFrobenius K p n g) = 1 ↔
      diagonalCharacterMap K g = 1 :=
  kernel_preimage_natural _ _

theorem rootAnnihilator_frobenius_iff (n : ℕ) (g : diagonalSL K) :
    diagonalCharacterMap K (diagonalFrobenius K p n g) ∈ e7RootAnnihilator K ↔
      diagonalCharacterMap K g ∈ e7RootAnnihilator K :=
  rootAnnihilator_preimage_natural _ _

end Feit.E7CoordinateLattice
