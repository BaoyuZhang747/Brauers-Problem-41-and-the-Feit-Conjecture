import Feit.FiniteBimoduleContractionR8
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! The finite extraction step for the original normal BDR comparison.
The right beta term has value beta(m inverse), since contraction multiplies
by beta(m). The actual rational-series interpretation of E and the published
projected-trace equality are separate source applications. No inverse-stability
of E, degree factor, cohomology identity or original radical comparison is assumed
by the projection calculation itself. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDNormalSeriesProjectionR57
open FiniteBimoduleContractionR8

variable {N M : Type} [Group N] [Group M] [Finite N] [Finite M]

private theorem contract_inverse (f : N → M → ℂ) (beta : M → ℂ) (n : N) :
    contract (fun x => f x.1 x.2⁻¹) beta n =
      characterInnerProduct beta (f n) := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  change (Nat.card M : ℂ)⁻¹ * (∑ m : M, f n m⁻¹ * beta m) =
    (Nat.card M : ℂ)⁻¹ * (∑ m : M, f n m * beta m⁻¹)
  apply congrArg (fun z : ℂ => (Nat.card M : ℂ)⁻¹ * z)
  exact Fintype.sum_equiv (Equiv.inv M)
    (fun m => f n m⁻¹ * beta m) (fun m => f n m * beta m⁻¹) (by
      intro m
      simp only [Equiv.inv_apply, inv_inv])

/-- The full right-series contribution on the same finite normal product. -/
def rightProjection (E : Finset (Irr M)) (t : N × M → ℂ) : N × M → ℂ :=
  fun x => ∑ psi : E, contract t (psi.val : M → ℂ) x.1 * psi.val x.2⁻¹

/-- Ordinary orthogonality recovers each prescribed beta contraction. -/
theorem contract_rightProjection (E : Finset (Irr M)) (t : N × M → ℂ)
    (beta : Irr M) (hbeta : beta ∈ E) :
    contract (rightProjection E t) (beta : M → ℂ) = contract t (beta : M → ℂ) := by
  classical
  funext n
  exact (contract_inverse
    (fun n m => ∑ psi : E, contract t (psi.val : M → ℂ) n * psi.val m)
    (beta : M → ℂ) n).trans
      (OrdinaryFiniteCharacterExpansionR6.pairing_sum
        (fun psi : E => psi.val) Subtype.val_injective
        (fun psi : E => contract t (psi.val : M → ℂ) n) ⟨beta, hbeta⟩)

private theorem contract_scalar (c : ℂ) (t : N × M → ℂ) (beta : M → ℂ) :
    contract (fun x => c * t x) beta = fun n => c * contract t beta n := by
  classical
  funext n
  unfold contract
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- A full projected trace equality gives the same scalar on each selected
contraction. The scalar may subsequently be the sign of the actual dimensions. -/
theorem contraction_of_projected_equality
    (E : Finset (Irr M)) (t₁ t₂ : N × M → ℂ) (c : ℂ)
    (hprojected : rightProjection E t₁ = fun x => c * rightProjection E t₂ x)
    (beta : Irr M) (hbeta : beta ∈ E) :
    contract t₁ (beta : M → ℂ) = fun n => c * contract t₂ (beta : M → ℂ) n := by
  calc
    contract t₁ (beta : M → ℂ) = contract (rightProjection E t₁) (beta : M → ℂ) :=
      (contract_rightProjection E t₁ beta hbeta).symm
    _ = contract (fun x => c * rightProjection E t₂ x) (beta : M → ℂ) :=
      congrArg (fun t => contract t (beta : M → ℂ)) hprojected
    _ = fun n => c * contract (rightProjection E t₂) (beta : M → ℂ) n :=
      contract_scalar c (rightProjection E t₂) (beta : M → ℂ)
    _ = fun n => c * contract t₂ (beta : M → ℂ) n := by
      rw [contract_rightProjection E t₂ beta hbeta]

end Feit.EvenDNormalSeriesProjectionR57
