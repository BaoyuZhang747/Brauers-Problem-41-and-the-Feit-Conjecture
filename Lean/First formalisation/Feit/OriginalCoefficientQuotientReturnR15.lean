import Feit.OrdinaryCoefficientQuotientReturnR15
import Feit.CoefficientBasisTraceR13

/-! The quotient character and semilinear return on the original vector space.
One fixed coordinate equivalence is used throughout; trace preservation is
proved and the same quotient character and same return map are transported back. -/
noncomputable section
namespace Feit.OriginalCoefficientQuotientReturnR15

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K H I V : Type*} [Field K] [Group H]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup V] [Module K V]

def coordinate (e : V ≃ₗ[K] (I → K)) (Ξ : Representation K H V) :
    Representation K H (I → K) :=
  (e.conjAlgEquiv K).toMonoidHom.comp Ξ

theorem coordinate_value (e : V ≃ₗ[K] (I → K))
    (Ξ : Representation K H V) (h : H) (x : V) :
    coordinate e Ξ h (e x) = e (Ξ h x) := by
  change e (Ξ h (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem coordinate_character [FiniteDimensional K V]
    (e : V ≃ₗ[K] (I → K)) (Ξ : Representation K H V) (h : H) :
    Representation.character (coordinate e Ξ) h = Representation.character Ξ h := by
  change LinearMap.trace K (I → K) (e.conj (Ξ h)) = LinearMap.trace K V (Ξ h)
  exact LinearMap.trace_conj' (Ξ h) e

theorem exists_return [Finite H] [FiniteDimensional K V]
    (e : V ≃ₗ[K] (I → K)) (N : Subgroup H) [N.Normal]
    (φ : K →+* ℂ) (Ξ : Representation K H V)
    [Representation.IsIrreducible
      (coordinateScalarExtension φ ((coordinate e Ξ).comp N.subtype))]
    (γ : K ≃+* K)
    (hfix : ∀ l : N, γ (Representation.character (Ξ.comp N.subtype) l) =
      Representation.character (Ξ.comp N.subtype) l) :
    ∃ ν : H ⧸ N →* Kˣ, ∃ A : V ≃ₛₗ[RingHomClass.toRingHom γ] V,
      (∀ l : N, ∀ x, A (Ξ l.val x) = Ξ l.val (A x)) ∧
      ∀ h x, A (Ξ h x) = (ν (QuotientGroup.mk' N h) : K) • Ξ h (A x) := by
  have hfix' (l : N) : γ (Representation.character ((coordinate e Ξ).comp N.subtype) l) =
      Representation.character ((coordinate e Ξ).comp N.subtype) l := by
    change γ (Representation.character (coordinate e (Ξ.comp N.subtype)) l) =
      Representation.character (coordinate e (Ξ.comp N.subtype)) l
    simpa only [coordinate_character] using hfix l
  obtain ⟨ν, A₀, hn, hr⟩ :=
    OrdinaryCoefficientQuotientReturnR15.exists_return N φ (coordinate e Ξ) γ hfix'
  let A : V ≃ₛₗ[RingHomClass.toRingHom γ] V := (e.trans A₀).trans e.symm
  refine ⟨ν, A, ?_, ?_⟩
  · intro l x
    have ht := congrArg e.symm (hn l (e x))
    change e.symm (A₀ (e (Ξ l.val (e.symm (e x))))) =
      e.symm (e (Ξ l.val (e.symm (A₀ (e x))))) at ht
    change e.symm (A₀ (e (Ξ l.val x))) = Ξ l.val (e.symm (A₀ (e x)))
    simpa only [e.symm_apply_apply] using ht
  · intro h x
    have ht := congrArg e.symm (hr h (e x))
    change e.symm (A₀ (e (Ξ h (e.symm (e x))))) =
      e.symm ((ν (QuotientGroup.mk' N h) : K) •
        e (Ξ h (e.symm (A₀ (e x))))) at ht
    change e.symm (A₀ (e (Ξ h x))) =
      (ν (QuotientGroup.mk' N h) : K) • Ξ h (e.symm (A₀ (e x)))
    simpa only [e.symm_apply_apply, e.symm.map_smul] using ht

end Feit.OriginalCoefficientQuotientReturnR15
