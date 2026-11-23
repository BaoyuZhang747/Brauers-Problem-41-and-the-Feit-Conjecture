import Feit.CyclicCocycleTheorem
import Feit.ExtensionGaloisCocycle

/-! Local fixed points and prescribed returns on an actual cyclic torsor.
This is the algebraic assembly used after the arithmetic local hypotheses
of `exc:local-global-extension` have supplied pointwise fixed points. -/

noncomputable section
namespace Feit.ExtensionGaloisCocycle

variable {Γ L X : Type*} [CommGroup Γ] [CommGroup L] [Torsor L X]
  (u : Γ →* MulAut L) (v : Γ →* Equiv.Perm X)

/-- Subtract a prescribed crossed cocycle from the actual affine action. -/
def correctedAction (h : Compatible u v) (k : Γ → L)
    (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ)) : Γ →* Equiv.Perm X where
  toFun σ := (Equiv.constSMul X (k σ)⁻¹) * v σ
  map_one' := by
    have h1 : k 1 = 1 := by
      have hh := hk 1 1
      exact (mul_left_cancel (show k 1 * 1 = k 1 * k 1 by simpa using hh)).symm
    ext x
    simp [h1]
  map_mul' σ τ := by
    ext x
    change (k (σ * τ))⁻¹ • v (σ * τ) x =
      (k σ)⁻¹ • v σ ((k τ)⁻¹ • v τ x)
    rw [h, map_inv, ← mul_smul, hk, mul_inv, map_mul]
    rfl

@[simp] theorem correctedAction_apply (h : Compatible u v) (k : Γ → L)
    (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ)) (σ : Γ) (x : X) :
    correctedAction u v h k hk σ x = (k σ)⁻¹ • v σ x := rfl

theorem correctedAction_compatible (h : Compatible u v) (k : Γ → L)
    (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ)) :
    Compatible u (correctedAction u v h k hk) := by
  intro σ b x
  simp only [correctedAction_apply]
  rw [h σ b x, ← mul_smul, ← mul_smul, mul_comm]

theorem correctedAction_fixed_iff (h : Compatible u v) (k : Γ → L)
    (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ)) (σ : Γ) (x : X) :
    correctedAction u v h k hk σ x = x ↔ v σ x = k σ • x := by
  rw [correctedAction_apply]
  constructor
  · intro hx
    have hh := congrArg (fun y : X => k σ • y) hx
    simpa using hh
  · intro hx
    simp [hx]

variable {n : ℕ} (e : L ≃* Multiplicative (ZMod n)) (w : Γ →* (ZMod n)ˣ)

theorem scalarDisplacement_pointwise_of_local_fixed
    (h : Compatible u v)
    (he : ∀ σ b, (e (u σ b)).toAdd = (w σ : ZMod n) * (e b).toAdd)
    (x : X) (hloc : ∀ σ, ∃ y : X, v σ y = y) :
    ScalarCocycle.IsPointwiseCoboundary w (scalarDisplacement v e x) := by
  intro σ
  obtain ⟨y, hy⟩ := hloc σ
  let b := x /ₛ y
  have hd : displacement v x σ = u σ b * b⁻¹ := by
    have hh := displacement_twist u v h y b σ
    have hy1 := (fixed_iff_displacement_one v y σ).mp hy
    simpa only [b, sdiv_smul, hy1, mul_one] using hh
  refine ⟨(e b).toAdd, ?_⟩
  change (e (displacement v x σ)).toAdd = _
  rw [hd, map_mul, map_inv]
  change (e (u σ b)).toAdd + -(e b).toAdd = _
  rw [he]
  ring

/-- Pointwise fixedness becomes a simultaneous fixed point when the
two-primary scalar image is cyclic. -/
theorem exists_fixed_of_local_fixed [Finite Γ]
    (h : Compatible u v)
    (he : ∀ σ b, (e (u σ b)).toAdd = (w σ : ZMod n) * (e b).toAdd)
    (hloc : ∀ σ, ∃ y : X, v σ y = y)
    (hcyc : IsCyclic (ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w).range) :
    ∃ x : X, ∀ σ, v σ x = x := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨c, hc⟩ := ScalarCocycle.cyclic_cocycle_of_two_primary_cyclic w
    (scalarDisplacement v e x) (scalarDisplacement_cocycle u v e w h he x)
    (scalarDisplacement_pointwise_of_local_fixed u v e w h he x hloc) hcyc
  exact ⟨(e.symm (Multiplicative.ofAdd c))⁻¹ • x,
    inverse_twist_fixed_of_scalar_coboundary u v e w h he x c hc⟩

/-- A prescribed return cocycle is realized by one torsor point once its
individual return equations are locally solvable and the two-primary
action is cyclic. The return identities are literal, not field shorthand. -/
theorem exists_prescribed_returns [Finite Γ]
    (h : Compatible u v)
    (he : ∀ σ b, (e (u σ b)).toAdd = (w σ : ZMod n) * (e b).toAdd)
    (k : Γ → L) (hk : ∀ σ τ, k (σ * τ) = k σ * u σ (k τ))
    (hloc : ∀ σ, ∃ y : X, v σ y = k σ • y)
    (hcyc : IsCyclic (ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) w).range) :
    ∃ x : X, ∀ σ, v σ x = k σ • x := by
  obtain ⟨x, hx⟩ := exists_fixed_of_local_fixed u (correctedAction u v h k hk) e w
    (correctedAction_compatible u v h k hk) he
    (fun σ => by
      obtain ⟨y, hy⟩ := hloc σ
      exact ⟨y, (correctedAction_fixed_iff u v h k hk σ y).mpr hy⟩) hcyc
  exact ⟨x, fun σ => (correctedAction_fixed_iff u v h k hk σ x).mp (hx σ)⟩

end Feit.ExtensionGaloisCocycle
