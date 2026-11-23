import Feit.FiniteCyclotomicFamily

/-! Enlarge actual coefficient fields through their specified inclusions.
The prescribed characters and their realizing equivalences are retained.
In particular a common family can contain both all required Brauer roots
and a separately prescribed extension's coefficient field. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit

variable {G I : Type*} [Group G] [Finite G] [Fintype I]

namespace FiniteCyclotomicRealisation

variable {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

def enlarge (m : ℕ) (hm : 0 < m) (hd : R.index ∣ m) :
    FiniteCyclotomicRealisation χ := by
  let T := coordinateScalarExtension R.field.subtype R.representation
  have hc : ∀ g i j, LinearMap.toMatrix' (T g) i j ∈ cyclotomicField m := by
    intro g i j
    rw [toMatrix_coordinateScalarExtension]
    exact cyclotomicField_le_of_dvd hd (LinearMap.toMatrix' (R.representation g) i j).property
  let S := CoordinateFieldRestriction.representation (cyclotomicField m) T hc
  have hS : coordinateScalarExtension (cyclotomicField m).subtype S = T :=
    CoordinateFieldRestriction.scalarExtension_eq (cyclotomicField m) T hc
  exact {
    index := m
    index_pos := hm
    exponent_dvd := R.exponent_dvd.trans hd
    representation := S
    equivalence := R.equivalence.trans {
      __ := LinearEquiv.refl ℂ (Fin χ.degree → ℂ)
      isIntertwining' g := by
        change T g = coordinateScalarExtension (cyclotomicField m).subtype S g
        exact congrArg (fun ρ => ρ g) hS.symm } }

@[simp] theorem enlarge_index (m : ℕ) (hm : 0 < m) (hd : R.index ∣ m) :
    (R.enlarge m hm hd).index = m := rfl

end FiniteCyclotomicRealisation

namespace FiniteCyclotomicFamily

variable {χ : I → Irr G} (R : FiniteCyclotomicFamily χ)

def enlarge (m : ℕ) (hm : 0 < m) (hd : R.index ∣ m) : FiniteCyclotomicFamily χ where
  index := m
  index_pos := hm
  exponent_dvd := R.exponent_dvd.trans hd
  representation i := ((R.member i).enlarge m hm hd).representation
  equivalence i := ((R.member i).enlarge m hm hd).equivalence

@[simp] theorem enlarge_index (m : ℕ) (hm : 0 < m) (hd : R.index ∣ m) :
    (R.enlarge m hm hd).index = m := rfl

end FiniteCyclotomicFamily

namespace BrauerRealisationInput

def finiteFamilyContaining (h : BrauerRealisationInput G) (χ : I → Irr G)
    (n : ℕ) (hn : 0 < n) : FiniteCyclotomicFamily χ :=
  let R := h.finiteFamily χ
  R.enlarge (Nat.lcm R.index n) (Nat.lcm_pos R.index_pos hn) (Nat.dvd_lcm_left _ _)

theorem dvd_finiteFamilyContaining_index (h : BrauerRealisationInput G) (χ : I → Irr G)
    (n : ℕ) (hn : 0 < n) : n ∣ (h.finiteFamilyContaining χ n hn).index :=
  Nat.dvd_lcm_right _ _

end BrauerRealisationInput
end Feit
