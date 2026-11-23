import Feit.SemidirectAffineOrbits

/-! Actual crossed cocycles define homomorphisms into affine groups. The
two-primary/three-primary combined orbit divides the translation-group size. -/

noncomputable section
namespace Feit.AffineCocycleOrbits

variable {Γ N G : Type*} [Group Γ] [Group N] [Group G]
  (φ : G →* MulAut N) (u : Γ →* G) (a : Γ → N)
  (ha : ∀ σ τ, a (σ * τ) = a σ * φ (u σ) (a τ))

include ha in
theorem cocycle_one : a 1 = 1 := by
  have hh := ha 1 1
  simp only [one_mul, map_one, MulAut.one_apply] at hh
  exact mul_left_cancel (show a 1 * a 1 = a 1 * 1 by simpa using hh.symm)

def hom : Γ →* (N ⋊[φ] G) where
  toFun σ := ⟨a σ, u σ⟩
  map_one' := by ext; exact cocycle_one φ u a ha; exact map_one u
  map_mul' σ τ := by ext; exact ha σ τ; exact map_mul u σ τ

variable {M H : Type*} [Group M] [Group H]
  (ψ : H →* MulAut M) (v : Γ →* H) (b : Γ → M)
  (hb : ∀ σ τ, b (σ * τ) = b σ * ψ (v σ) (b τ))

local instance : MulAction (N ⋊[φ] G) N := SemidirectAffineOrbits.action φ
local instance : MulAction (M ⋊[ψ] H) M := SemidirectAffineOrbits.action ψ
local instance : MulAction ((N ⋊[φ] G) × (M ⋊[ψ] H)) (N × M) :=
  CoprimeProductOrbits.coordinateAction

include ha hb in
theorem card_range_dvd [Finite N] [Finite G] [Finite M] [Finite H]
    (hG : IsPGroup 2 G) (hH : IsPGroup 3 H) {k l : ℕ}
    (hN : Nat.card N = 2 ^ k) (hM : Nat.card M = 3 ^ l) (x : N) (y : M) :
    Nat.card (Set.range (fun σ : Γ =>
      (a σ * φ (u σ) x, b σ * ψ (v σ) y))) ∣ 2 ^ k * 3 ^ l := by
  let f := (hom φ u a ha).prod (hom ψ v b hb)
  have he : Set.range (fun σ : Γ => (a σ * φ (u σ) x, b σ * ψ (v σ) y)) =
      MulAction.orbit f.range (x, y) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact MulAction.mem_orbit_iff.mpr ⟨f.rangeRestrict σ, rfl⟩
    · intro hz
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hz
      obtain ⟨σ, hσ⟩ := g.property
      refine ⟨σ, ?_⟩
      change (g.val.1.left * φ g.val.1.right x,
        g.val.2.left * ψ g.val.2.right y) = z at hg
      rw [← hσ] at hg
      exact hg
  rw [he]
  exact SemidirectAffineOrbits.card_orbit_dvd φ ψ hG hH hN hM f.range x y

end Feit.AffineCocycleOrbits
