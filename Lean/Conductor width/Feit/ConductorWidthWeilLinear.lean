import Feit.ConductorWidthHeisOperators
import Feit.ConductorWidthHeisParity

/-! A genuine representation of the ORIGINAL group of Heisenberg symmetries.
Projective operators, their common factor, parity, and determinant correction
are all constructed from the stated actual representation and group action.
No splitting or extension-existence premise is used. Trace normalization on
the acting group remains a separate obligation. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension

variable {F E H A V : Type*} [Field F] [AddCommGroup E] [Module F E] [Fintype E]
  [Group H] [Finite H] [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

theorem exists_heisenberg_linear_action
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    (a : A →* MulAut H)
    (hinv : ∀ x : A, ∀ h : H, ρ.character (a x h) = ρ.character h)
    (B : E →ₗ[F] E →ₗ[F] F)
    (halt : ∀ v, B v v = 0) (hnd : ∀ w : E, w ≠ 0 → ∃ v, B v w ≠ 0)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h2 : (2 : F) ≠ 0)
    (lift : E → H) (hlift0 : lift 0 = 1)
    (hW : ∀ v w, ρ (lift v) * ρ (lift w) =
      ψ ((2 : F)⁻¹ * B v w) • ρ (lift (v + w)))
    (d : ℕ) (hd : 0 < d) (hcard : Fintype.card E = d ^ 2)
    (htrace : ∀ v, ρ.character (lift v) = if v = 0 then (d : ℂ) else 0)
    (e : A → E ≃ E) (hact : ∀ x v, a x (lift v) = lift (e x v)) :
    ∃ R : Representation ℂ A V,
      ∀ x h, R x * ρ h = ρ (a x h) * R x := by
  let W := fun v => ρ (lift v)
  have hW0 : W 0 = 1 := by simp [W, hlift0]
  have hJ := heisenbergParity_sq B halt hnd ψ hψ h2 W hW0 hW d hd hcard
  have htr := heisenbergParity_trace d hd W htrace
  have hc (x : A) : Commute (heisenbergParity d W)
      (actionOperator ρ a hinv x : Module.End ℂ V) := by
    apply heisenbergParity_commute d W _ (e x)
    intro v
    change (actionOperator ρ a hinv x : Module.End ℂ V) * ρ (lift v) =
      ρ (lift (e x v)) * (actionOperator ρ a hinv x : Module.End ℂ V)
    rw [← hact]
    exact actionOperator_covariance ρ a hinv x (lift v)
  obtain ⟨b, R, hb1, hR⟩ := exists_linearization_of_trace_one_involution
    (actionFactor ρ a hinv) (actionOperator ρ a hinv)
    (actionOperator_mul ρ a hinv) (actionOperator_one ρ a hinv)
    (heisenbergParity d W) hJ htr hc
  refine ⟨R, ?_⟩
  intro x h
  rw [hR, smul_mul_assoc, mul_smul_comm, actionOperator_covariance ρ a hinv]

end Feit.ConductorWidthWeil
