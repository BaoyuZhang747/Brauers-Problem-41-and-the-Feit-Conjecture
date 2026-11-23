import Feit.CarterFieldRankOneTransportR14

/-! Field covariance of the original character-labelled Carter root set.
The representative commutation and rank-one constituent conditions are derived
from the same field action; no Gamma invariance hypothesis is introduced. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSplitRootCarrierR14.FieldAction

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} {C : RootCoordinates P b D}
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) {d : ℕ}

theorem fieldRho_character (J : Finset I)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (l : C.levi J) :
    (F.fieldRho J ρ).character l = ρ.character ((F.phiLevi J).symm l) := rfl

theorem phiLevi_conjugate (J : Finset I) (w : D.W)
    (h : ∀ l : C.levi J,
      (C.representative w)⁻¹ * (l : G) * C.representative w ∈ C.levi J)
    (l : C.levi J) :
    F.phiLevi J ⟨(C.representative w)⁻¹ * (l : G) * C.representative w, h l⟩ =
      ⟨(C.representative w)⁻¹ * (F.phiLevi J l : G) * C.representative w,
        h (F.phiLevi J l)⟩ := by
  apply Subtype.ext
  change F.phi ((C.representative w)⁻¹ * (l : G) * C.representative w) =
    (C.representative w)⁻¹ * F.phi (l : G) * C.representative w
  rw [map_mul, map_mul, map_inv, F.fixes_representatives]

theorem phiLevi_symm_conjugate (J : Finset I) (w : D.W)
    (h : ∀ l : C.levi J,
      (C.representative w)⁻¹ * (l : G) * C.representative w ∈ C.levi J)
    (l : C.levi J) :
    (F.phiLevi J).symm
      ⟨(C.representative w)⁻¹ * (l : G) * C.representative w, h l⟩ =
      ⟨(C.representative w)⁻¹ * ((F.phiLevi J).symm l : G) * C.representative w,
        h ((F.phiLevi J).symm l)⟩ := by
  have hn : F.phi.symm (C.representative w) = C.representative w := by
    apply F.phi.injective
    rw [MulEquiv.apply_symm_apply, F.fixes_representatives]
  apply Subtype.ext
  change F.phi.symm ((C.representative w)⁻¹ * (l : G) * C.representative w) =
    (C.representative w)⁻¹ * F.phi.symm (l : G) * C.representative w
  rw [map_mul, map_mul, map_inv, hn]

theorem pairStabilizes_field_iff (J : Finset I)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (w : D.W) :
    pairStabilizes C J (F.fieldRho J ρ) w ↔ pairStabilizes C J ρ w := by
  constructor
  · rintro ⟨hJ, h, hχ⟩
    refine ⟨hJ, h, ?_⟩
    intro l
    have hc := hχ (F.phiLevi J l)
    simp only [F.fieldRho_character] at hc
    rw [← F.phiLevi_conjugate J w h l] at hc
    simpa only [MulEquiv.symm_apply_apply] using hc
  · rintro ⟨hJ, h, hχ⟩
    refine ⟨hJ, h, ?_⟩
    intro l
    simp only [F.fieldRho_character]
    rw [F.phiLevi_symm_conjugate J w h l]
    exact hχ ((F.phiLevi J).symm l)

theorem Gamma_field (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Gamma C hgeo longest J (F.fieldRho J ρ) = Gamma C hgeo longest J ρ := by
  ext a
  simp only [Gamma, Set.mem_setOf_eq, F.pairStabilizes_field_iff,
    F.unequalRankOneDegrees_field_iff]

theorem relativeGamma_field (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    relativeGamma C hgeo longest J (F.fieldRho J ρ) =
      relativeGamma C hgeo longest J ρ := by
  unfold relativeGamma
  rw [F.Gamma_field]

theorem positiveRelativeGamma_field (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (J : Finset I)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    positiveRelativeGamma C hgeo longest J (F.fieldRho J ρ) =
      positiveRelativeGamma C hgeo longest J ρ := by
  unfold positiveRelativeGamma
  rw [F.Gamma_field]

end Feit.CarterSplitRootCarrierR14.FieldAction
