import Feit.CyclicSquareAmbientR19
import Mathlib.Logic.Equiv.Prod

/-! A cyclic action that interchanges two labels has the square subgroup as
the stabilizer of an unequal pair. The ambient specialization retains the
literal inclusion of the original normal group and cyclic square subgroup.
Identification of this label action with a constituent action is separate. -/

noncomputable section
namespace Feit.CyclicPairStabilizerR20

theorem zpow_mod_two {H : Type*} [Group H] (h : H) (hs : h ^ 2 = 1) (z : ℤ) :
    h ^ (z % 2) = h ^ z := by
  calc
    h ^ (z % 2) = h ^ (z % 2 + 2 * (z / 2)) := by
      simp only [zpow_add, zpow_mul, zpow_ofNat, hs, one_zpow, mul_one]
    _ = h ^ z := by rw [Int.emod_add_mul_ediv]

theorem pair_fixed_iff_square {H ι : Type*} [Group H]
    (g : H) (f : H →* Equiv.Perm (ι × ι))
    (hgen : f g = Equiv.prodComm ι ι)
    (i j : ι) (hne : i ≠ j) (a : H) (ha : a ∈ Subgroup.zpowers g) :
    f a (i, j) = (i, j) ↔ a ∈ Subgroup.zpowers (g ^ 2) := by
  have hswap : (Equiv.prodComm ι ι : Equiv.Perm (ι × ι)) ^ 2 = 1 := by
    rw [pow_two]
    ext p <;> rfl
  constructor
  · intro hfix
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [map_zpow, hgen] at hfix
    have hmod := zpow_mod_two (Equiv.prodComm ι ι) hswap z
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨z / 2, ?_⟩
      have hz' : (2 : ℤ) * (z / 2) = z := by
        simpa only [hz, zero_add] using Int.emod_add_mul_ediv z 2
      calc
        (g ^ 2) ^ (z / 2) = g ^ ((2 : ℤ) * (z / 2)) := by
          rw [zpow_mul, zpow_ofNat]
        _ = g ^ z := by rw [hz']
    · have hp : Equiv.prodComm ι ι (i, j) = (i, j) := by
        simpa only [hz, zpow_one] using
          ((congrArg (fun p : Equiv.Perm (ι × ι) => p (i, j)) hmod).trans hfix)
      exact False.elim (hne (congrArg Prod.fst hp).symm)
  · rintro ⟨z, rfl⟩
    rw [map_zpow, map_pow, hgen, hswap, one_zpow]
    rfl

open CyclicAutomorphismAmbient

/-- Under the explicit original label action, the literal square subgroup is
exactly the stabilizer of each unequal pair. No equality with inertia is an input. -/
theorem ambient_pair_fixed_iff_square {G ι : Type*} [Group G] (φ : MulAut G)
    (f : Ambient φ →* Equiv.Perm (ι × ι))
    (hnormal : ∀ g : G, f (SemidirectProduct.inl g) = 1)
    (hgen : f (CyclicAutomorphismRepresentationR14.generatorElement φ) =
      Equiv.prodComm ι ι)
    (i j : ι) (hne : i ≠ j) (a : Ambient φ) :
    f a (i, j) = (i, j) ↔ a ∈ CyclicSquareAmbientR19.squareSubgroup φ := by
  let fc : Subgroup.zpowers φ →* Equiv.Perm (ι × ι) :=
    f.comp SemidirectProduct.inr
  have hcgen : fc (generatorAut φ) = Equiv.prodComm ι ι := hgen
  have ha : a.right ∈ Subgroup.zpowers (generatorAut φ) := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
    apply Subgroup.mem_zpowers_iff.mpr
    exact ⟨z, Subtype.ext hz⟩
  have hfa : f a = fc a.right := by
    calc
      f a = f (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right) :=
        congrArg f (SemidirectProduct.inl_left_mul_inr_right a).symm
      _ = fc a.right := by rw [map_mul, hnormal, one_mul]; rfl
  rw [hfa, pair_fixed_iff_square (generatorAut φ) fc hcgen i j hne a.right ha,
    CyclicSquareAmbientR19.mem_squareSubgroup]
  constructor
  · rintro ⟨z, hz⟩
    apply Subgroup.mem_zpowers_iff.mpr
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z, hz⟩
    apply Subgroup.mem_zpowers_iff.mpr
    exact ⟨z, Subtype.ext hz⟩

end Feit.CyclicPairStabilizerR20
