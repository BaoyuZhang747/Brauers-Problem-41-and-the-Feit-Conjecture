import Feit.ExtensionGaloisCocycle
import Feit.ScalarCocyclePrimaryCRT

/-! The canonical fixed point of a cyclic extension torsor, obtained by
joining the derived primary scalar corrections. Both existence and
uniqueness concern the actual torsor point. The later character theorem
supplies the concrete torsor and the primary witnesses from root exclusion. -/

noncomputable section
namespace Feit.CanonicalExtensionTorsor

open ExtensionGaloisCocycle

variable {Γ L X : Type*} [CommGroup Γ] [CommGroup L] [Torsor L X]

/-- Prime-by-prime invertible displacement implies a unique actual fixed
point, with no assumption that the acting group is finite. -/
theorem exists_unique_fixed {n : ℕ} (hn : n ≠ 0)
    (u : Γ →* MulAut L) (v : Γ →* Equiv.Perm X)
    (e : L ≃* Multiplicative (ZMod n)) (w : Γ →* (ZMod n)ˣ)
    (h : Compatible u v)
    (he : ∀ (σ : Γ) (b : L), (e (u σ b)).toAdd = (w σ : ZMod n) * (e b).toAdd)
    (hunit : ∀ p : n.primeFactors, ∃ δ : Γ,
      IsUnit (ScalarCocycle.primaryReduction n p (w δ : ZMod n) - 1)) :
    ∃! x : X, ∀ σ : Γ, v σ x = x := by
  classical
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨c, hc, hu⟩ := ScalarCocycle.exists_unique_coboundary_primary hn w
    (scalarDisplacement v e x) (scalarDisplacement_cocycle u v e w h he x) hunit
  refine ⟨(e.symm (Multiplicative.ofAdd c))⁻¹ • x,
    inverse_twist_fixed_of_scalar_coboundary u v e w h he x c hc, ?_⟩
  intro y hy
  let b : L := (y /ₛ x)⁻¹
  have hyb : b⁻¹ • x = y := by simp [b]
  have hb : ∀ σ, displacement v x σ = u σ b * b⁻¹ :=
    (inverse_twist_fixed_iff u v h x b).mp (by simpa only [hyb] using hy)
  have hscalar : ∀ σ, scalarDisplacement v e x σ =
      ((w σ : ZMod n) - 1) * (e b).toAdd := by
    intro σ
    change (e (displacement v x σ)).toAdd = _
    rw [hb σ, map_mul e, map_inv e b]
    change (e (u σ b)).toAdd + -(e b).toAdd = _
    rw [he]
    ring
  have hbc : (e b).toAdd = c := hu (e b).toAdd hscalar
  have hbe : b = e.symm (Multiplicative.ofAdd c) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact congrArg Multiplicative.ofAdd hbc
  rw [← hbe]
  exact hyb.symm

end Feit.CanonicalExtensionTorsor
