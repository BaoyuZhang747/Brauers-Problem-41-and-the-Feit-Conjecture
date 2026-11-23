import Feit.GroupSchemeFixedPointActionR8
import Feit.SignedGaloisOperatorFieldR7

/-! Select the original nonisolated character's lower character from the
registered universal signed-series bijection, on the SAME fixed groups and
ordinary induction operator. Full fixed centralizer containment is deduced
only after the explicit connected/full centralizer identification. The actual
dual Levi and ordinary DL interpretation remain precise source obligations;
no source condition, raw-case factory or character-field model is assumed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalSignedLeviSelectionR55
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem full_fixed_centralizer_le {D : Type*} [Group D]
    (FD : D →* D) (t : D) (connected Lstar : Subgroup D)
    (hconnected : Subgroup.centralizer ({t} : Set D) = connected)
    (hLevi : connected ≤ Lstar) :
    Subgroup.centralizer ({t} : Set D) ⊓ SkewFixedPoints.fixedSubgroup FD ≤ Lstar := by
  exact inf_le_left.trans (hconnected.le.trans hLevi)

variable (k : Type) [Field k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} (F : End G) (FL : End L)
  [Finite (fixedPoints k F)] [Finite (fixedPoints k FL)]
  {D : Type} [Group D] (FD : D →* D) (Lstar : Subgroup D)
  (semisimple : Set D)
  (upperSeries : D → Set (Irr (fixedPoints k F)))
  (lowerSeries : D → Set (Irr (fixedPoints k FL)))
  (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (fixedPoints k F → cyclotomicClosure))

/-- TRI51-S1, instantiated at the same selected parameter and character.
The sign and unique theta are selected internally; coefficient covariance
then gives the literal complex value-field containment. -/
theorem exists_original_theta
    (hDL : ∀ t ∈ semisimple, FD t = t →
      Subgroup.centralizer ({t} : Set D) ⊓ SkewFixedPoints.fixedSubgroup FD ≤ Lstar →
      ∀ xi : Irr (fixedPoints k F), xi ∈ upperSeries t →
      ∃ b : Bool, ∃! theta : Irr (fixedPoints k FL), theta ∈ lowerSeries t ∧
        ∀ x, xi x = ((-1 : cyclotomicClosure)^b.toNat * R theta.closureValue x : ℂ))
    (hGalois : ∀ t ∈ semisimple, FD t = t →
      ∀ theta : Irr (fixedPoints k FL), theta ∈ lowerSeries t →
      ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) x,
        R (fun y => sigma (theta.closureValue y)) x = sigma (R theta.closureValue x))
    (t : D) (ht : t ∈ semisimple) (hFt : FD t = t)
    (connected : Subgroup D)
    (hconnected : Subgroup.centralizer ({t} : Set D) = connected)
    (hLevi : connected ≤ Lstar)
    (chi : Irr (fixedPoints k F)) (hchi : chi ∈ upperSeries t) :
    ∃ (b : Bool) (theta : Irr (fixedPoints k FL)),
      theta ∈ lowerSeries t ∧
      (∀ x, chi x = ((-1 : cyclotomicClosure)^b.toNat * R theta.closureValue x : ℂ)) ∧
      chi.field ≤ theta.field ∧
      (∀ beta : Irr (fixedPoints k FL), beta ∈ lowerSeries t →
        (∀ x, chi x = ((-1 : cyclotomicClosure)^b.toNat * R beta.closureValue x : ℂ)) →
        beta = theta) := by
  obtain ⟨b, theta, htheta, hunique⟩ := hDL t ht hFt
    (full_fixed_centralizer_le FD t connected Lstar hconnected hLevi) chi hchi
  exact ⟨b, theta, htheta.1, htheta.2,
    SignedGaloisOperatorFieldR7.field_le R chi theta b.toNat htheta.2
      (hGalois t ht hFt theta htheta.1),
    fun beta hb heq => hunique beta ⟨hb, heq⟩⟩

end Feit.TrialityOriginalSignedLeviSelectionR55
