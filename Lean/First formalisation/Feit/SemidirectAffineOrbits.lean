import Feit.CoprimeProductOrbits
import Mathlib.GroupTheory.SemidirectProduct

/-! Prime-power affine transformation groups. The semidirect action is
constructed, its prime-group property follows from the actual cardinality,
and its two-coordinate orbits satisfy the required relative divisibility. -/

noncomputable section
namespace Feit.SemidirectAffineOrbits

variable {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

abbrev action : MulAction (N ⋊[φ] G) N where
  smul g n := g.left * φ g.right n
  one_smul n := by
    change (1 : N) * φ (1 : G) n = n
    simp
  mul_smul g h n := by
    change (g.left * φ g.right h.left) * φ (g.right * h.right) n =
      g.left * φ g.right (h.left * φ h.right n)
    simp [mul_assoc]

theorem finite [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G) SemidirectProduct.equivProd.symm

theorem isPGroup [Finite N] [Finite G] {p : ℕ} [Fact p.Prime]
    (hN : IsPGroup p N) (hG : IsPGroup p G) : IsPGroup p (N ⋊[φ] G) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hG
  apply IsPGroup.of_card (n := a + b)
  rw [SemidirectProduct.card, ha, hb, pow_add]

variable {M H : Type*} [Group M] [Group H] (ψ : H →* MulAut M)
  [Finite N] [Finite G] [Finite M] [Finite H]

local instance : MulAction (N ⋊[φ] G) N := action φ
local instance : MulAction (M ⋊[ψ] H) M := action ψ
local instance : MulAction ((N ⋊[φ] G) × (M ⋊[ψ] H)) (N × M) :=
  CoprimeProductOrbits.coordinateAction

theorem card_orbit_dvd (hG : IsPGroup 2 G) (hH : IsPGroup 3 H)
    {a b : ℕ} (hN : Nat.card N = 2 ^ a) (hM : Nat.card M = 3 ^ b)
    (U : Subgroup ((N ⋊[φ] G) × (M ⋊[ψ] H))) (x : N) (y : M) :
    Nat.card (MulAction.orbit U (x, y)) ∣ 2 ^ a * 3 ^ b := by
  let : Finite (N ⋊[φ] G) := finite φ
  let : Finite (M ⋊[ψ] H) := finite ψ
  exact CoprimeProductOrbits.card_orbit_dvd_two_three
    (isPGroup φ (IsPGroup.of_card hN) hG)
    (isPGroup ψ (IsPGroup.of_card hM) hH) U hN hM x y

end Feit.SemidirectAffineOrbits
