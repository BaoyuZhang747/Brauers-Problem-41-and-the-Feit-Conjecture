import Feit.CompactSupportEquivariantContextR9
import Feit.FiniteBimoduleContractionR8

/-! Ordinary proper-Levi comparison from an actual equivariant projection.
For the original application, the projection is the cited Frobenius case,
and the constant trace is the literal normal-product restriction of the
constructed fibre-product action. The BDR shift is independent of the rank sign.
No trace equality or final comparison is stored in the geometric input. -/
noncomputable section
set_option Elab.async false
open CategoryTheory
namespace Feit.ProperLeviFrobeniusComparisonR35
open ClassicalCompactSupportInterfaceR8

variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
variable {N M A : Type} [Group N] [Group M] [Group A] [Finite N] [Finite M]

/-- The same-C geometric projection joins BDR to the ordinary DL definition. -/
theorem comparison_from_equivariant_projection
    (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (ell : CoefficientPrime p) (X : Geometry k)
    (action : A →* Aut X.obj) (normalProduct : N × M →* A)
    (D : CompactSupportEquivariantContextR9.Input k (N × M))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr M)) (d : ℕ)
    (hBDR : ∀ theta : Irr M, theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action (normalProduct x)) (theta : M → ℂ) =
          fun n => (-1 : ℂ)^d * FiniteBimoduleContractionR8.contract
            (eulerTrace C D.source ell D.sourceAction) (theta : M → ℂ) n)
    (hDL : ∀ theta : Irr M, theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (theta : M → ℂ) =
          fun n => (R theta.realization.closureCharacter n : ℂ)) :
    ∀ theta : Irr M, theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action (normalProduct x)) (theta : M → ℂ) =
          fun n => (-1 : ℂ)^d * (R theta.realization.closureCharacter n : ℂ) := by
  intro theta htheta
  have hv : eulerTrace C D.source ell D.sourceAction =
      eulerTrace C D.target ell D.targetAction :=
    funext (CompactSupportEquivariantContextR9.comparison hp C hSupport hIso ell D)
  have h := hBDR theta htheta
  rw [hv, hDL theta htheta] at h
  exact h

end Feit.ProperLeviFrobeniusComparisonR35
