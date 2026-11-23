import Feit.ConductorWidthParityLin
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp

/-! Parity from an actual finite Heisenberg representation, without choosing
a polarization or Schrödinger coordinates. The normalized sum of vector
lifts is an involution of trace one. Its covariance under every actual
linear symmetry is proved by reindexing that same finite sum. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.ConductorWidthWeil

variable {F E V : Type*} [Field F] [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup V] [Module ℂ V]

theorem symplectic_character_sum (B : E →ₗ[F] E →ₗ[F] F)
    (hnd : ∀ w : E, w ≠ 0 → ∃ v, B v w ≠ 0)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h2 : (2 : F) ≠ 0) (w : E) :
    ∑ v : E, ψ ((2 : F)⁻¹ * B v w) = if w = 0 then (Fintype.card E : ℂ) else 0 := by
  classical
  by_cases hw : w = 0
  · subst w
    simp
  · rw [if_neg hw]
    let f : E →ₗ[F] F := (2 : F)⁻¹ • B.flip w
    let φ : AddChar E ℂ := ψ.compAddMonoidHom f.toAddMonoidHom
    have hsurj : Function.Surjective f := by
      obtain ⟨v, hv⟩ := hnd w hw
      intro t
      refine ⟨(2 * t / B v w) • v, ?_⟩
      change (2 : F)⁻¹ * B ((2 * t / B v w) • v) w = t
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
    have hn : φ ≠ 1 := by
      intro he
      apply hψ
      ext t
      obtain ⟨v, rfl⟩ := hsurj t
      exact congrArg (fun χ : AddChar E ℂ => χ v) he
    exact AddChar.sum_eq_zero_of_ne_one hn

def heisenbergParity (d : ℕ) (W : E → Module.End ℂ V) : Module.End ℂ V :=
  (d : ℂ)⁻¹ • ∑ v : E, W v

theorem heisenberg_sum_square (B : E →ₗ[F] E →ₗ[F] F)
    (halt : ∀ v, B v v = 0) (hnd : ∀ w : E, w ≠ 0 → ∃ v, B v w ≠ 0)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h2 : (2 : F) ≠ 0)
    (W : E → Module.End ℂ V) (hW0 : W 0 = 1)
    (hW : ∀ v w, W v * W w = ψ ((2 : F)⁻¹ * B v w) • W (v + w)) :
    (∑ v : E, W v) * (∑ v : E, W v) = (Fintype.card E : ℂ) • (1 : Module.End ℂ V) := by
  classical
  have hr (v : E) : ∑ w : E, W v * W w =
      ∑ w : E, ψ ((2 : F)⁻¹ * B v w) • W w := by
    apply Fintype.sum_equiv (Equiv.addLeft v)
    intro w
    change W v * W w = ψ ((2 : F)⁻¹ * B v (v + w)) • W (v + w)
    rw [hW, map_add, halt, zero_add]
  rw [Finset.sum_mul_sum]
  simp_rw [hr]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, symplectic_character_sum B hnd ψ hψ h2]
  simp [hW0]

theorem heisenbergParity_sq (B : E →ₗ[F] E →ₗ[F] F)
    (halt : ∀ v, B v v = 0) (hnd : ∀ w : E, w ≠ 0 → ∃ v, B v w ≠ 0)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h2 : (2 : F) ≠ 0)
    (W : E → Module.End ℂ V) (hW0 : W 0 = 1)
    (hW : ∀ v w, W v * W w = ψ ((2 : F)⁻¹ * B v w) • W (v + w))
    (d : ℕ) (hd : 0 < d) (hcard : Fintype.card E = d ^ 2) :
    heisenbergParity d W * heisenbergParity d W = 1 := by
  rw [heisenbergParity, smul_mul_smul_comm,
    heisenberg_sum_square B halt hnd ψ hψ h2 W hW0 hW, smul_smul, hcard]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * ((d ^ 2 : ℕ) : ℂ) = 1 := by
    push_cast
    field_simp
  rw [he, one_smul]

theorem heisenbergParity_trace [FiniteDimensional ℂ V]
    (d : ℕ) (hd : 0 < d) (W : E → Module.End ℂ V)
    (htrace : ∀ v, LinearMap.trace ℂ V (W v) = if v = 0 then (d : ℂ) else 0) :
    LinearMap.trace ℂ V (heisenbergParity d W) = 1 := by
  classical
  simp only [heisenbergParity, map_smul, map_sum, htrace]
  simp [hd.ne']

theorem heisenbergParity_commute (d : ℕ) (W : E → Module.End ℂ V)
    (T : Module.End ℂ V) (e : E ≃ E)
    (hT : ∀ v, T * W v = W (e v) * T) : Commute (heisenbergParity d W) T := by
  have he : ∑ v : E, W (e v) = ∑ v : E, W v := e.sum_comp W
  have hc : T * (∑ v : E, W v) = (∑ v : E, W v) * T := by
    rw [Finset.mul_sum]
    simp_rw [hT]
    rw [← Finset.sum_mul, he]
  show heisenbergParity d W * T = T * heisenbergParity d W
  simp only [heisenbergParity, smul_mul_assoc, mul_smul_comm, hc]

end Feit.ConductorWidthWeil
