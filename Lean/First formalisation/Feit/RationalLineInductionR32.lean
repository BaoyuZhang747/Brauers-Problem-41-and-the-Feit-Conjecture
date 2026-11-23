import Feit.CoinducedRadicalBaseChangeR13
import Feit.G2QuadraticBorelInductionR31

/-! A rational-valued inducing line has an actual rational coinduced carrier.
The scalar-extension equivalence lands in the SAME complex induced representation,
with its original right action; no rational form of that ambient is assumed. -/
noncomputable section
namespace Feit.RationalLineInductionR32
open scoped TensorProduct
set_option Elab.async false

variable {G : Type*} [Group G] (ell : G →* ℂˣ)
  (hrat : ∀ g, ∃ c : ℚ, (ell g : ℂ) = (c : ℂ))

def rationalValue (g : G) : ℚ := Classical.choose (hrat g)

theorem rationalValue_cast (g : G) :
    (rationalValue ell hrat g : ℂ) = (ell g : ℂ) :=
  (Classical.choose_spec (hrat g)).symm

def rationalScalar : G →* ℚ where
  toFun := rationalValue ell hrat
  map_one' := by
    apply Rat.cast_injective (α := ℂ)
    rw [rationalValue_cast, Rat.cast_one]
    simp
  map_mul' g h := by
    apply (algebraMap ℚ ℂ).injective
    change (rationalValue ell hrat (g * h) : ℂ) =
      ((rationalValue ell hrat g * rationalValue ell hrat h : ℚ) : ℂ)
    simp only [Rat.cast_mul, rationalValue_cast, map_mul, Units.val_mul]

def rationalLine : Representation ℚ G (Fin 1 → ℚ) :=
  (Algebra.lsmul ℚ ℚ (Fin 1 → ℚ)).toMonoidHom.comp (rationalScalar ell hrat)

theorem coordinate_extension :
    coordinateScalarExtension (algebraMap ℚ ℂ) (rationalLine ell hrat) =
      linearCharacterRepresentation ell := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.toMatrix'.injective
  rw [toMatrix_coordinateScalarExtension]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have hij : i = j := Subsingleton.elim _ _
  subst j
  change algebraMap ℚ ℂ
      (rationalValue ell hrat g * (Pi.single i (1 : ℚ) : Fin 1 → ℚ) i) =
    (ell g : ℂ) * (Pi.single i (1 : ℂ) : Fin 1 → ℂ) i
  simpa using rationalValue_cast ell hrat g

section Induction
variable {A : Type*} [Group A] [Fintype A] (Q : Subgroup A)
  (mu : Q →* ℂˣ) (hmu : ∀ q, ∃ c : ℚ, (mu q : ℂ) = (c : ℂ))

local instance subgroupFintype : Fintype Q := Fintype.ofFinite Q

abbrev Space := Representation.coindV Q.subtype (rationalLine mu hmu)

def rationalInduction : Representation ℚ A (Space Q mu hmu) :=
  Representation.coind Q.subtype (rationalLine mu hmu)

def complexificationEquiv : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) (rationalInduction Q mu hmu))
    (finiteInducedRepresentation Q (linearCharacterRepresentation mu)) := by
  have e := CoinducedRadicalBaseChangeR13.representationEquiv
    (F := ℂ) Q.subtype (rationalLine mu hmu)
  rw [coordinate_extension] at e
  exact e

#check complexificationEquiv
end Induction
end Feit.RationalLineInductionR32
