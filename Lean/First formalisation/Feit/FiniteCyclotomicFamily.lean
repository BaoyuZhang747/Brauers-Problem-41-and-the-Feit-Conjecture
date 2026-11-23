import Feit.FiniteCyclotomicRealisation

/-! A finite family of actual ordinary irreducible characters has one common
finite cyclotomic coefficient field, obtained from its actual matrices. The
only realization premise is the already isolated Brauer realization input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit

variable {G I : Type*} [Group G] [Finite G] [Fintype I]

structure FiniteCyclotomicFamily (χ : I → Irr G) where
  index : ℕ
  index_pos : 0 < index
  exponent_dvd : Monoid.exponent G ∣ index
  representation : ∀ i, Representation (cyclotomicField index) G
    (Fin (χ i).realization.degree → cyclotomicField index)
  equivalence : ∀ i, Representation.Equiv (χ i).realization.representation
    (coordinateScalarExtension (cyclotomicField index).subtype (representation i))

namespace BrauerRealisationInput

theorem finiteFamily_nonempty (h : BrauerRealisationInput G) (χ : I → Irr G) :
    Nonempty (FiniteCyclotomicFamily χ) := by
  classical
  let R i := h.realise (χ i).realization
  let : Fintype G := Fintype.ofFinite G
  let J := Σ i : I, G × Fin (χ i).realization.degree × Fin (χ i).realization.degree
  let values : J → ℂ := fun x =>
    ((LinearMap.toMatrix' ((R x.1).representation x.2.1) x.2.2.1 x.2.2.2 :
      cyclotomicClosure) : ℂ)
  obtain ⟨b, hb, hcoeff⟩ := finite_values_in_cyclotomicField values
    (fun x => (LinearMap.toMatrix' ((R x.1).representation x.2.1) x.2.2.1 x.2.2.2).property)
  let m := Nat.lcm b (Monoid.exponent G)
  have hm : 0 < m := Nat.lcm_pos hb (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
  have hd : Monoid.exponent G ∣ m := Nat.dvd_lcm_right _ _
  have hc : ∀ i g a d, LinearMap.toMatrix'
      (coordinateScalarExtension cyclotomicClosure.subtype (R i).representation g) a d ∈
        cyclotomicField m := by
    intro i g a d
    rw [toMatrix_coordinateScalarExtension]
    exact cyclotomicField_le_of_dvd (Nat.dvd_lcm_left _ _) (hcoeff ⟨i, g, a, d⟩)
  let T i := (R i).finiteRealisationOfCoefficients m hm hd (hc i)
  exact ⟨⟨m, hm, hd, fun i => (T i).representation, fun i => (T i).equivalence⟩⟩

def finiteFamily (h : BrauerRealisationInput G) (χ : I → Irr G) :
    FiniteCyclotomicFamily χ := Classical.choice (h.finiteFamily_nonempty χ)

end BrauerRealisationInput

namespace FiniteCyclotomicFamily

variable {χ : I → Irr G} (R : FiniteCyclotomicFamily χ)

abbrev field : IntermediateField ℚ ℂ := cyclotomicField R.index

def member (i : I) : FiniteCyclotomicRealisation (χ i).realization :=
  ⟨R.index, R.index_pos, R.exponent_dvd, R.representation i, R.equivalence i⟩

instance field_finiteDimensional : FiniteDimensional ℚ R.field := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  exact cyclotomicField_finiteDimensional R.index

instance field_numberField : NumberField R.field where
  to_charZero := inferInstance
  to_finiteDimensional := R.field_finiteDimensional

instance field_isGalois : IsGalois ℚ R.field := by
  let : NeZero R.index := ⟨R.index_pos.ne'⟩
  exact cyclotomicField_isGalois R.index

theorem affords (i : I) (g : G) :
    ((R.representation i).character g : ℂ) = χ i g := by
  exact ((R.member i).affords g).trans (congrFun (χ i).realization_character g)

theorem character_field_le (i : I) : (χ i).field ≤ R.field := by
  rw [← (χ i).realization_field]
  exact (R.member i).character_field_le

end FiniteCyclotomicFamily
end Feit
