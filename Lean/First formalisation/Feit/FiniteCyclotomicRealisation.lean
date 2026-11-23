import Feit.BrauerRealisation
import Feit.CharacterTypes
import Feit.CyclotomicRootExclusionFinite
import Mathlib.NumberTheory.NumberField.Basic

/-! Actual finite cyclotomic realizations for the integral extension detectors.
The reviewed Brauer input supplies matrices in the cyclotomic closure. Finitely
many matrix coefficients then lie in one finite cyclotomic field. Restricting
those coefficients gives an actual representation and a complex equivalence
to the prescribed ordinary representation. This does not identify a field of
realization with the smaller field of character values. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit

namespace CoordinateFieldRestriction

variable {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
  (K : IntermediateField ℚ ℂ) (R : Representation ℂ G (ι → ℂ))
  (hR : ∀ g i j, LinearMap.toMatrix' (R g) i j ∈ K)

def matrices : G →* Matrix ι ι K where
  toFun g i j := ⟨LinearMap.toMatrix' (R g) i j, hR g i j⟩
  map_one' := by
    apply Matrix.map_injective K.subtype.injective
    change LinearMap.toMatrix' (R 1) = (1 : Matrix ι ι K).map K.subtype
    simp only [map_one, LinearMap.toMatrix'_one,
      Matrix.map_one K.subtype (map_zero _) (map_one _)]
  map_mul' g h := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    simp only [MonoidHom.map_mul, LinearMap.toMatrix'_apply, Module.End.mul_apply,
      Matrix.mul_apply, IntermediateField.coe_sum, IntermediateField.coe_mul]
    exact congrFun (congrFun (LinearMap.toMatrix'_mul (R g) (R h)) i) j

def representation : Representation K G (ι → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (matrices K R hR)

theorem toMatrix_representation (g : G) :
    LinearMap.toMatrix' (representation K R hR g) = matrices K R hR g :=
  LinearMap.toMatrix'_toLin' _

/-- Entrywise inclusion recovers the original operators, not only their trace. -/
theorem scalarExtension_eq :
    coordinateScalarExtension K.subtype (representation K R hR) = R := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.toMatrix'.injective
  rw [toMatrix_coordinateScalarExtension, toMatrix_representation]
  rfl

end CoordinateFieldRestriction

variable {G : Type*} [Group G] [Finite G]

/-- Actual finite coefficient data affording the prescribed ordinary character. -/
structure FiniteCyclotomicRealisation (χ : OrdinaryIrreducibleCharacter G) where
  index : ℕ
  index_pos : 0 < index
  exponent_dvd : Monoid.exponent G ∣ index
  representation : Representation (cyclotomicField index) G
    (Fin χ.degree → cyclotomicField index)
  equivalence : Representation.Equiv χ.representation
    (coordinateScalarExtension (cyclotomicField index).subtype representation)

namespace CyclotomicCharacterRealisation

variable {χ : OrdinaryIrreducibleCharacter G} (R : CyclotomicCharacterRealisation χ)

theorem exists_finite_matrix_field :
    ∃ m : ℕ, 0 < m ∧ Monoid.exponent G ∣ m ∧
      ∀ g i j, LinearMap.toMatrix'
        (coordinateScalarExtension cyclotomicClosure.subtype R.representation g) i j ∈
          cyclotomicField m := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨b, hb, hcoeff⟩ := finite_values_in_cyclotomicField
    (fun p : G × Fin χ.degree × Fin χ.degree =>
      ((LinearMap.toMatrix' (R.representation p.1) p.2.1 p.2.2 : cyclotomicClosure) : ℂ))
    (fun p => (LinearMap.toMatrix' (R.representation p.1) p.2.1 p.2.2).property)
  refine ⟨Nat.lcm b (Monoid.exponent G),
    Nat.lcm_pos hb (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite),
    Nat.dvd_lcm_right _ _, ?_⟩
  intro g i j
  rw [toMatrix_coordinateScalarExtension]
  exact cyclotomicField_le_of_dvd (Nat.dvd_lcm_left _ _) (hcoeff (g, i, j))

def finiteRealisationOfCoefficients (m : ℕ) (hm : 0 < m)
    (hdiv : Monoid.exponent G ∣ m)
    (hcoeff : ∀ (g : G) (i j : Fin χ.degree), LinearMap.toMatrix'
      (coordinateScalarExtension cyclotomicClosure.subtype R.representation g) i j ∈
        cyclotomicField m) : FiniteCyclotomicRealisation χ := by
  generalize hT : coordinateScalarExtension cyclotomicClosure.subtype R.representation = T at hcoeff
  let S : Representation (cyclotomicField m) G (Fin χ.degree → cyclotomicField m) :=
    CoordinateFieldRestriction.representation (G := G) (ι := Fin χ.degree) (cyclotomicField m)
    T hcoeff
  have hS : coordinateScalarExtension (cyclotomicField m).subtype S = T :=
    CoordinateFieldRestriction.scalarExtension_eq (G := G) (ι := Fin χ.degree)
      (cyclotomicField m) T hcoeff
  exact {
    index := m
    index_pos := hm
    exponent_dvd := hdiv
    representation := S
    equivalence := R.equivalence.trans {
      __ := LinearEquiv.refl ℂ (Fin χ.degree → ℂ)
      isIntertwining' g := by
        change coordinateScalarExtension cyclotomicClosure.subtype R.representation g =
          coordinateScalarExtension (cyclotomicField m).subtype S g
        exact congrArg (fun T => T g) (hT.trans hS.symm) } }

include R in
theorem finiteRealisation_nonempty : Nonempty (FiniteCyclotomicRealisation χ) := by
  obtain ⟨m, hm, hdiv, hcoeff⟩ := R.exists_finite_matrix_field
  exact ⟨R.finiteRealisationOfCoefficients m hm hdiv hcoeff⟩

/-- Restrict all coefficients simultaneously to their constructed finite field. -/
def finiteRealisation : FiniteCyclotomicRealisation χ :=
  Classical.choice R.finiteRealisation_nonempty

end CyclotomicCharacterRealisation

namespace FiniteCyclotomicRealisation

variable {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

abbrev field : IntermediateField ℚ ℂ := cyclotomicField R.index

instance field_finiteDimensional : FiniteDimensional ℚ R.field := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  exact cyclotomicField_finiteDimensional R.index

instance field_numberField : NumberField R.field where
  to_charZero := inferInstance
  to_finiteDimensional := R.field_finiteDimensional

instance field_isGalois : IsGalois ℚ R.field := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  exact cyclotomicField_isGalois R.index

omit [Finite G] in
theorem field_le_closure : R.field ≤ cyclotomicClosure :=
  cyclotomicField_le_closure R.index_pos

omit [Finite G] in
theorem affords (g : G) : (R.representation.character g : ℂ) = χ.character g := by
  have h := congrFun (Representation.char_iso R.equivalence) g
  rw [coordinateScalarExtension_character] at h
  exact h.symm

omit [Finite G] in
theorem character_field_le : χ.field ≤ R.field := by
  apply characterField_le_iff.mpr
  intro g
  rw [← R.affords g]
  exact (R.representation.character g).property

omit [Finite G] in
theorem roots_field_le : cyclotomicField (Monoid.exponent G) ≤ R.field :=
  cyclotomicField_le_of_dvd R.exponent_dvd

end FiniteCyclotomicRealisation

/-- The only realization input is the existing reviewed Brauer theorem. -/
def BrauerRealisationInput.finiteRealise (h : BrauerRealisationInput G)
    (χ : OrdinaryIrreducibleCharacter G) : FiniteCyclotomicRealisation χ :=
  (h.realise χ).finiteRealisation

/-- The prescribed character is the actual trace subtype used by the detectors. -/
def BrauerRealisationInput.finiteRealiseIrr (h : BrauerRealisationInput G)
    (χ : Irr G) : FiniteCyclotomicRealisation χ.realization := h.finiteRealise χ.realization

theorem BrauerRealisationInput.finiteRealiseIrr_affords (h : BrauerRealisationInput G)
    (χ : Irr G) (g : G) :
    ((h.finiteRealiseIrr χ).representation.character g : ℂ) = χ g := by
  rw [FiniteCyclotomicRealisation.affords, χ.realization_character]

end Feit
