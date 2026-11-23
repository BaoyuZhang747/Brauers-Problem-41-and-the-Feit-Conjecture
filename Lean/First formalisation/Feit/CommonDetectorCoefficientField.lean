import Feit.FiniteCyclotomicFamilyEnlargement

/-! One actual finite cyclotomic field simultaneously realizes a prescribed
ambient character and every ordinary character of a finite normal-family
index. It also contains all prime-regular roots needed for both groups.
This is coefficient data only, not an assumed detector conclusion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit

variable {A N I : Type*} [Group A] [Finite A] [Group N] [Finite N] [Fintype I]

structure CommonDetectorCoefficientField (X : Irr A) (χ : I → Irr N) where
  normalFamily : FiniteCyclotomicFamily χ
  ambient_exponent_dvd : Monoid.exponent A ∣ normalFamily.index
  ambientRepresentation : Representation normalFamily.field A
    (Fin X.realization.degree → normalFamily.field)
  ambientEquivalence : Representation.Equiv X.realization.representation
    (coordinateScalarExtension normalFamily.field.subtype ambientRepresentation)
  ambient_card_dvd : Nat.card A ∣ normalFamily.index
  normal_card_dvd : Nat.card N ∣ normalFamily.index

namespace CommonDetectorCoefficientField

def ambientRealisation {X : Irr A} {χ : I → Irr N}
    (D : CommonDetectorCoefficientField X χ) : FiniteCyclotomicRealisation X.realization :=
  ⟨D.normalFamily.index, D.normalFamily.index_pos, D.ambient_exponent_dvd,
    D.ambientRepresentation, D.ambientEquivalence⟩

theorem nonempty (X : Irr A) (χ : I → Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N) :
    Nonempty (CommonDetectorCoefficientField X χ) := by
  let T := hA.finiteRealiseIrr X
  let n := Nat.lcm (Nat.card A) (Nat.lcm (Nat.card N) T.index)
  have hn : 0 < n := Nat.lcm_pos Nat.card_pos (Nat.lcm_pos Nat.card_pos T.index_pos)
  let R := hN.finiteFamilyContaining χ n hn
  have hd : n ∣ R.index := hN.dvd_finiteFamilyContaining_index χ n hn
  have hT : T.index ∣ R.index :=
    (Nat.dvd_lcm_right (Nat.card N) T.index).trans ((Nat.dvd_lcm_right _ _).trans hd)
  let U := T.enlarge R.index R.index_pos hT
  exact ⟨⟨R, U.exponent_dvd, U.representation, U.equivalence,
    (Nat.dvd_lcm_left _ _).trans hd,
    (Nat.dvd_lcm_left (Nat.card N) T.index).trans ((Nat.dvd_lcm_right _ _).trans hd)⟩⟩

def choose (X : Irr A) (χ : I → Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N) :
    CommonDetectorCoefficientField X χ := Classical.choice (nonempty X χ hA hN)

end CommonDetectorCoefficientField
end Feit
