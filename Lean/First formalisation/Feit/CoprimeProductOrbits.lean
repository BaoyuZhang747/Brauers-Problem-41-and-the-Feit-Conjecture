import Feit.CoprimeProductSubgroups
import Feit.PGroupOrbitDivisibility

/-! Actual product orbits for subgroups of coprime-order groups, including
the relative divisibility step in the two-prime affine orbit argument. -/

noncomputable section
namespace Feit.CoprimeProductOrbits

open MulAction

variable {G H α β : Type*} [Group G] [Group H] [MulAction G α] [MulAction H β]

abbrev coordinateAction : MulAction (G × H) (α × β) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := by ext <;> exact one_smul _ _
  mul_smul g h x := by ext <;> exact mul_smul _ _ _

local instance : MulAction (G × H) (α × β) := coordinateAction

def orbitEquiv (U : Subgroup (G × H))
    (hcard : (Nat.card G).Coprime (Nat.card H)) (x : α) (y : β) :
    orbit U (x, y) ≃
      orbit (U.map (MonoidHom.fst G H)) x × orbit (U.map (MonoidHom.snd G H)) y where
  toFun z := by
    refine (⟨z.val.1, ?_⟩, ⟨z.val.2, ?_⟩)
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp z.property
      exact mem_orbit_iff.mpr ⟨⟨g.val.1, ⟨g.val, g.property, rfl⟩⟩,
        congrArg Prod.fst hg⟩
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp z.property
      exact mem_orbit_iff.mpr ⟨⟨g.val.2, ⟨g.val, g.property, rfl⟩⟩,
        congrArg Prod.snd hg⟩
  invFun z := by
    refine ⟨(z.1.val, z.2.val), ?_⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp z.1.property
    obtain ⟨h, hh⟩ := mem_orbit_iff.mp z.2.property
    have hm : (g.val, h.val) ∈ U := by
      exact (CoprimeProductSubgroups.eq_product U hcard).ge ⟨g.property, h.property⟩
    exact mem_orbit_iff.mpr ⟨⟨(g.val, h.val), hm⟩, Prod.ext hg hh⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem card_orbit_product [Finite α] [Finite β] (U : Subgroup (G × H))
    (hcard : (Nat.card G).Coprime (Nat.card H)) (x : α) (y : β) :
    Nat.card (orbit U (x, y)) =
      Nat.card (orbit (U.map (MonoidHom.fst G H)) x) *
      Nat.card (orbit (U.map (MonoidHom.snd G H)) y) := by
  rw [Nat.card_congr (orbitEquiv U hcard x y), Nat.card_prod]

/-- Divisibility by the product of coordinate sizes, proved from the actual
two prime-group actions and with no orbit-size premise. -/
theorem card_orbit_dvd_two_three [Finite G] [Finite H] [Finite α] [Finite β]
    (hG : IsPGroup 2 G) (hH : IsPGroup 3 H) (U : Subgroup (G × H))
    {a b : ℕ} (hα : Nat.card α = 2 ^ a) (hβ : Nat.card β = 3 ^ b)
    (x : α) (y : β) : Nat.card (orbit U (x, y)) ∣ 2 ^ a * 3 ^ b := by
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp hH
  have hcard : (Nat.card G).Coprime (Nat.card H) := by
    rw [hc, hd]
    exact (by norm_num : Nat.Coprime 2 3).pow c d
  rw [card_orbit_product U hcard]
  exact Nat.mul_dvd_mul
    (PGroupOrbitDivisibility.card_orbit_dvd (hG.to_subgroup _) hα x)
    (PGroupOrbitDivisibility.card_orbit_dvd (hH.to_subgroup _) hβ y)

end Feit.CoprimeProductOrbits
