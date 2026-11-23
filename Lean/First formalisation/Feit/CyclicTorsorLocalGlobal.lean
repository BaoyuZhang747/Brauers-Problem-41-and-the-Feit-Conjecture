import Feit.CyclicCocycleInfiniteAction
import Feit.CyclicCocycleTorsor

/-! Simultaneous prescribed returns for an arbitrary coefficient group.
Only its cyclic scalar torsor is finite; the actual coefficient group may
be the full automorphism group of the cyclotomic closure. -/

noncomputable section
namespace Feit.ExtensionGaloisCocycle

variable {Γ L X : Type*} [CommGroup Γ] [CommGroup L] [Torsor L X]
  (u : Γ →* MulAut L) (v : Γ →* Equiv.Perm X)
  {n : ℕ} (e : L ≃* Multiplicative (ZMod n)) (w : Γ →* (ZMod n)ˣ)
  (h : Compatible u v)
  (he : ∀ σ b, (e (u σ b)).toAdd = (w σ : ZMod n) * (e b).toAdd)

include h he

theorem scalarDisplacement_eq_of_fixed (x y : X) (σ : Γ) (hy : v σ y = y) :
    scalarDisplacement v e x σ = ((w σ : ZMod n) - 1) * (e (x /ₛ y)).toAdd := by
  have hd : displacement v x σ = u σ (x /ₛ y) * (x /ₛ y)⁻¹ := by
    have hh := displacement_twist u v h y (x /ₛ y) σ
    have hy1 := (fixed_iff_displacement_one v y σ).mp hy
    simpa only [sdiv_smul, hy1, mul_one] using hh
  change (e (displacement v x σ)).toAdd = _
  rw [hd, map_mul, map_inv]
  change (e (u σ (x /ₛ y))).toAdd + -(e (x /ₛ y)).toAdd = _
  rw [he]
  ring

theorem exists_fixed_of_local_fixed_any_group
    (hloc : ∀ σ, ∃ y : X, v σ y = y)
    (hcyc : IsCyclic (ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w).range) :
    ∃ x : X, ∀ σ, v σ x = x := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨c, hc⟩ := ScalarCocycle.cyclic_cocycle_of_two_primary_cyclic_any_group w
    (scalarDisplacement v e x) (scalarDisplacement_cocycle u v e w h he x)
    (scalarDisplacement_pointwise_of_local_fixed u v e w h he x hloc) hcyc
  exact ⟨(e.symm (Multiplicative.ofAdd c))⁻¹ • x,
    inverse_twist_fixed_of_scalar_coboundary u v e w h he x c hc⟩

theorem exists_fixed_of_local_fixed_subgroup
    (hloc : ∀ σ, ∃ y : X, v σ y = y) (Δ : Subgroup Γ)
    (himage : ∀ σ, ∃ δ : Δ,
      ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w δ =
      ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w σ)
    (hΔ : ∃ y : X, ∀ δ : Δ, v δ y = y) : ∃ x : X, ∀ σ, v σ x = x := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨y, hy⟩ := hΔ
  obtain ⟨c, hc⟩ := ScalarCocycle.cyclic_cocycle_of_subgroup_any_group w
    (scalarDisplacement v e x) (scalarDisplacement_cocycle u v e w h he x)
    (scalarDisplacement_pointwise_of_local_fixed u v e w h he x hloc) Δ himage
    ⟨(e (x /ₛ y)).toAdd, fun δ => scalarDisplacement_eq_of_fixed u v e w h he x y δ (hy δ)⟩
  exact ⟨(e.symm (Multiplicative.ofAdd c))⁻¹ • x,
    inverse_twist_fixed_of_scalar_coboundary u v e w h he x c hc⟩

theorem exists_prescribed_returns_any_group
    (k : Γ → L) (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ))
    (hloc : ∀ σ, ∃ y : X, v σ y = k σ • y)
    (hcyc : IsCyclic (ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w).range) :
    ∃ x : X, ∀ σ, v σ x = k σ • x := by
  obtain ⟨x, hx⟩ := exists_fixed_of_local_fixed_any_group u (correctedAction u v h k hk) e w
    (correctedAction_compatible u v h k hk) he
    (fun σ => by
      obtain ⟨y, hy⟩ := hloc σ
      exact ⟨y, (correctedAction_fixed_iff u v h k hk σ y).mpr hy⟩) hcyc
  exact ⟨x, fun σ => (correctedAction_fixed_iff u v h k hk σ x).mp (hx σ)⟩

theorem exists_prescribed_returns_subgroup
    (k : Γ → L) (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ))
    (hloc : ∀ σ, ∃ y : X, v σ y = k σ • y) (Δ : Subgroup Γ)
    (himage : ∀ σ, ∃ δ : Δ,
      ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w δ =
      ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w σ)
    (hΔ : ∃ y : X, ∀ δ : Δ, v δ y = k δ • y) :
    ∃ x : X, ∀ σ, v σ x = k σ • x := by
  obtain ⟨x, hx⟩ := exists_fixed_of_local_fixed_subgroup u (correctedAction u v h k hk) e w
    (correctedAction_compatible u v h k hk) he
    (fun σ => by
      obtain ⟨y, hy⟩ := hloc σ
      exact ⟨y, (correctedAction_fixed_iff u v h k hk σ y).mpr hy⟩) Δ himage
    (by
      obtain ⟨y, hy⟩ := hΔ
      exact ⟨y, fun δ => (correctedAction_fixed_iff u v h k hk δ y).mpr (hy δ)⟩)
  exact ⟨x, fun σ => (correctedAction_fixed_iff u v h k hk σ x).mp (hx σ)⟩

end Feit.ExtensionGaloisCocycle
