import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Group.UniqueProds.Basic

/-! A positive multiple of any prescribed positive modulus has a power
image with unique products in every finitely generated commutative group.
The finite factor is killed explicitly; no torsion-free premise is supplied. -/
noncomputable section
namespace Feit.FiniteGeneratedPowerImageR11

/-- Projection to the unique-product factor is injective on these powers. -/
theorem uniqueProds_powerRange_of_equiv
    (G A B : Type*) [CommGroup G] [CommGroup A] [CommGroup B]
    [Finite B] [UniqueProds A] (e : G ≃* A × B) (M0 : ℕ) :
    UniqueProds ((powMonoidHom (α := G) (M0 * Nat.card B)).range) := by
  let R : Subgroup G := (powMonoidHom (α := G) (M0 * Nat.card B)).range
  let first : G →* A := (MonoidHom.fst A B).comp e.toMonoidHom
  let second : G →* B := (MonoidHom.snd A B).comp e.toMonoidHom
  have hsnd (x : R) : second x.val = 1 := by
    obtain ⟨a, ha⟩ := x.property
    change a ^ (M0 * Nat.card B) = x.val at ha
    rw [← ha, map_pow, pow_mul]
    exact pow_card_eq_one'
  let projection : R →* A := first.comp R.subtype
  refine UniqueProds.of_injective_mulHom projection.toMulHom ?_ inferInstance
  intro x y hxy
  apply Subtype.ext
  apply e.injective
  apply Prod.ext
  · exact hxy
  · exact (hsnd x).trans (hsnd y).symm

/-- The actual power-image subgroup is a unique-product group, with a
positive exponent divisible by the supplied positive modulus. -/
theorem exists_uniqueProds_powerRange (G : Type*) [CommGroup G] [Group.FG G]
    (M0 : ℕ) (hM0 : 0 < M0) :
    ∃ M : ℕ, 0 < M ∧ M0 ∣ M ∧ UniqueProds ((powMonoidHom (α := G) M).range) := by
  obtain ⟨ι, j, hι, hj, p, hp, n, ⟨e⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  letI : Fintype ι := hι
  letI : Fintype j := hj
  letI : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let B := (i : ι) → Multiplicative (ZMod (p i ^ n i))
  letI : Finite B := inferInstance
  refine ⟨M0 * Nat.card B, mul_pos hM0 Nat.card_pos, dvd_mul_right M0 _, ?_⟩
  exact uniqueProds_powerRange_of_equiv G (j → Multiplicative ℤ) B e M0

end Feit.FiniteGeneratedPowerImageR11
