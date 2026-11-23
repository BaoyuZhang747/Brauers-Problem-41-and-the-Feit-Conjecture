import Feit.CyclicPairStabilizerR20

/-! The original canonical type-A pair parametrization gives the literal
character stabilizer. Its injectivity and equivariance are the precise
published Jordan/Harish-Chandra dictionary, before any chosen character.
No character fixedness, inertia equality, extension or matched pair is an
input. In particular the unequal unitary case still needs odd-inertia. -/
noncomputable section
namespace Feit.E8FiveOriginalLabelInertiaR51
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {G I : Type*} [Group G] (phi : MulAut G)
  (labels : Ambient phi →* Equiv.Perm (I × I))
  (hnormal : ∀ g : G, labels (SemidirectProduct.inl g) = 1)
  (hgenerator : labels (generatorElement phi) = Equiv.prodComm I I)
  (characters : (I × I) → G → ℂ)
  (hinjective : Function.Injective characters)
  (hequivariant : ∀ (a : Ambient phi) (pair : I × I) (g : G),
    characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
      characters (labels a pair) g)

include hnormal hgenerator hinjective hequivariant in
/-- The SAME prescribed character with unequal labels has exactly the original
square subgroup as its conjugation stabilizer. -/
theorem unequal_character_fixed_iff_square (i j : I) (hne : i ≠ j)
    (a : Ambient phi) :
    (∀ g, characters (i,j)
      (a.left * (a.right : MulAut G) g * a.left⁻¹) = characters (i,j) g) ↔
      a ∈ CyclicSquareAmbientR19.squareSubgroup phi := by
  have hiff : (∀ g, characters (i,j)
      (a.left * (a.right : MulAut G) g * a.left⁻¹) = characters (i,j) g) ↔
      labels a (i,j) = (i,j) := by
    constructor
    · intro h
      apply hinjective
      funext g
      rw [← hequivariant]
      exact h g
    · intro h g
      rw [hequivariant, h]
  exact hiff.trans (CyclicPairStabilizerR20.ambient_pair_fixed_iff_square
    phi labels hnormal hgenerator i j hne a)

include hnormal hgenerator hequivariant in
/-- Equal labels are fixed by the whole literal original semidirect actor. -/
theorem equal_character_fixed (i : I) (a : Ambient phi) :
    ∀ g, characters (i,i)
      (a.left * (a.right : MulAut G) g * a.left⁻¹) = characters (i,i) g := by
  let fc : Subgroup.zpowers phi →* Equiv.Perm (I × I) :=
    labels.comp SemidirectProduct.inr
  have hfa : labels a = fc a.right := by
    calc
      labels a = labels (SemidirectProduct.inl a.left *
          SemidirectProduct.inr a.right) :=
        congrArg labels (SemidirectProduct.inl_left_mul_inr_right a).symm
      _ = fc a.right := by rw [map_mul, hnormal, one_mul]; rfl
  have hgen : fc (generatorAut phi) = Equiv.prodComm I I := hgenerator
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
  have hz' : (generatorAut phi) ^ z = a.right := Subtype.ext hz
  have hswap : (Equiv.prodComm I I : Equiv.Perm (I × I)) ^ 2 = 1 := by
    rw [pow_two]
    ext pair <;> rfl
  have hmod := CyclicPairStabilizerR20.zpow_mod_two (Equiv.prodComm I I) hswap z
  have hfix : labels a (i,i) = (i,i) := by
    rw [hfa, ← hz', map_zpow, hgen, ← hmod]
    rcases Int.emod_two_eq_zero_or_one z with hzero | hone
    · simp only [hzero, zpow_zero, Equiv.Perm.one_apply]
    · simp only [hone, zpow_one]
      rfl
  intro g
  rw [hequivariant, hfix]

#check unequal_character_fixed_iff_square
#check equal_character_fixed
end Feit.E8FiveOriginalLabelInertiaR51
