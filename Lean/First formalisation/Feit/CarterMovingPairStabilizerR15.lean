import Feit.CarterMovingRankOneR15
import Feit.CarterRepresentativeCharacterR15

/-! The actual character-labelled pair stabilizer under an original Weyl
representative. The chosen section's torus defect is absorbed by inner
character invariance, not by assuming a multiplicative section. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovingPairStabilizerR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingLeviEquivR15 CarterMovingRankOneR15
open CarterRepresentativeCharacterR15

theorem character_pullback {A B K V : Type*} [Monoid A] [Monoid B]
    [Field K] [AddCommGroup V] [Module K V]
    (f : B →* A) (ρ : Representation K A V) (x : B) :
    Representation.character (ρ.comp f) x = ρ.character (f x) := rfl

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem imageSimple_conjugate_iff (w v : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') :
    C.imageSimple (w * v * w⁻¹) J' = J' ↔ C.imageSimple v J = J := by
  have he : C.imageSimple (w * v * w⁻¹) J' =
      C.imageSimple w (C.imageSimple v J) := by
    have hact (a : I) : C.act (w * v * w⁻¹) (C.act w a) =
        C.act w (C.act v a) := by
      simp [RootCoordinates.act]
    rw [← hJ]
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨C.act v z,
        Finset.mem_map.mpr ⟨z, hz, rfl⟩, (hact z).symm⟩
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨C.act w z,
        Finset.mem_map.mpr ⟨z, hz, rfl⟩, hact z⟩
  rw [he, ← hJ]
  exact (Finset.map_injective (C.act w).toEmbedding).eq_iff

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem inverse_representative_mem (v : D.W) (J : Finset I)
    (hv : C.imageSimple v J = J) (l : C.levi J) :
    (C.representative v)⁻¹ * (l : G) * C.representative v ∈ C.levi J := by
  apply (levi_mem_iff C hBN hroot v J J hv _).mp
  simpa [MulAut.conj_apply, mul_assoc] using l.property

theorem moving_inverse_value (w v : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (hv : C.imageSimple v J = J) (l : C.levi J) :
    (leviEquiv C hBN hroot w J J' hJ
      ⟨(C.representative v)⁻¹ * (l : G) * C.representative v,
        inverse_representative_mem C hBN hroot v J hv l⟩ : G) =
      (C.representative w * C.representative v * (C.representative w)⁻¹)⁻¹ *
        (leviEquiv C hBN hroot w J J' hJ l : G) *
        (C.representative w * C.representative v * (C.representative w)⁻¹) := by
  change C.representative w *
    ((C.representative v)⁻¹ * (l : G) * C.representative v) *
      (C.representative w)⁻¹ =
    (C.representative w * C.representative v * (C.representative w)⁻¹)⁻¹ *
      (C.representative w * (l : G) * (C.representative w)⁻¹) *
      (C.representative w * C.representative v * (C.representative w)⁻¹)
  simp [mul_inv_rev, mul_assoc]

include hBN hroot in
theorem moving_inverse_mem (w v : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (hv : C.imageSimple v J = J) (l : C.levi J') :
    (C.representative w * C.representative v * (C.representative w)⁻¹)⁻¹ *
      (l : G) * (C.representative w * C.representative v * (C.representative w)⁻¹)
        ∈ C.levi J' := by
  obtain ⟨x, rfl⟩ := (leviEquiv C hBN hroot w J J' hJ).surjective l
  rw [← moving_inverse_value C hBN hroot w v J J' hJ hv x]
  exact (leviEquiv C hBN hroot w J J' hJ
    ⟨(C.representative v)⁻¹ * (x : G) * C.representative v,
      inverse_representative_mem C hBN hroot v J hv x⟩).property

theorem moving_inverse_equiv (w v : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (hv : C.imageSimple v J = J) (l : C.levi J) :
    leviEquiv C hBN hroot w J J' hJ
      ⟨(C.representative v)⁻¹ * (l : G) * C.representative v,
        inverse_representative_mem C hBN hroot v J hv l⟩ =
      ⟨(C.representative w * C.representative v * (C.representative w)⁻¹)⁻¹ *
        (leviEquiv C hBN hroot w J J' hJ l : G) *
        (C.representative w * C.representative v * (C.representative w)⁻¹),
        moving_inverse_mem C hBN hroot w v J J' hJ hv
          (leviEquiv C hBN hroot w J J' hJ l)⟩ :=
  Subtype.ext (moving_inverse_value C hBN hroot w v J J' hJ hv l)

theorem moved_character (w : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (l : C.levi J) :
    (movedRho C hBN hroot w J J' hJ ρ).character
      (leviEquiv C hBN hroot w J J' hJ l) = ρ.character l := by
  unfold movedRho
  rw [character_pullback]
  exact congrArg ρ.character ((leviEquiv C hBN hroot w J J' hJ).symm_apply_apply l)

theorem moving_character (w v : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (hv : C.imageSimple v J = J) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (l : C.levi J) :
    (movedRho C hBN hroot w J J' hJ ρ).character
      ⟨(C.representative (w * v * w⁻¹))⁻¹ *
        (leviEquiv C hBN hroot w J J' hJ l : G) *
        C.representative (w * v * w⁻¹),
        inverse_representative_mem C hBN hroot (w * v * w⁻¹) J'
          ((imageSimple_conjugate_iff C w v J J' hJ).mpr hv)
          (leviEquiv C hBN hroot w J J' hJ l)⟩ =
      ρ.character ⟨(C.representative v)⁻¹ * (l : G) * C.representative v,
        inverse_representative_mem C hBN hroot v J hv l⟩ := by
  rw [← conjugate_representative_character C J'
    (movedRho C hBN hroot w J J' hJ ρ) w v
    (inverse_representative_mem C hBN hroot (w * v * w⁻¹) J'
      ((imageSimple_conjugate_iff C w v J J' hJ).mpr hv))
    (moving_inverse_mem C hBN hroot w v J J' hJ hv)
    (leviEquiv C hBN hroot w J J' hJ l)]
  rw [← moving_inverse_equiv C hBN hroot w v J J' hJ hv l]
  exact moved_character C hBN hroot w J J' hJ ρ _

theorem pairStabilizes_moving_iff (w v : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    pairStabilizes C J' (movedRho C hBN hroot w J J' hJ ρ) (w * v * w⁻¹) ↔
      pairStabilizes C J ρ v := by
  have hi := imageSimple_conjugate_iff C w v J J' hJ
  by_cases hv : C.imageSimple v J = J
  · have hv' := hi.mpr hv
    constructor
    · rintro ⟨_, _, hχ⟩
      refine ⟨hv, inverse_representative_mem C hBN hroot v J hv, ?_⟩
      intro l
      have ht := hχ (leviEquiv C hBN hroot w J J' hJ l)
      change (movedRho C hBN hroot w J J' hJ ρ).character
        ⟨_, inverse_representative_mem C hBN hroot (w * v * w⁻¹) J' hv'
          (leviEquiv C hBN hroot w J J' hJ l)⟩ =
        (movedRho C hBN hroot w J J' hJ ρ).character
          (leviEquiv C hBN hroot w J J' hJ l) at ht
      rwa [moving_character C hBN hroot w v J J' hJ hv ρ,
        moved_character C hBN hroot w J J' hJ ρ] at ht
    · rintro ⟨_, _, hχ⟩
      refine ⟨hv', inverse_representative_mem C hBN hroot (w * v * w⁻¹) J' hv', ?_⟩
      intro l
      obtain ⟨x, rfl⟩ := (leviEquiv C hBN hroot w J J' hJ).surjective l
      rw [moving_character C hBN hroot w v J J' hJ hv ρ,
        moved_character C hBN hroot w J J' hJ ρ]
      exact hχ x
  · constructor
    · intro ht
      exact (hv (hi.mp ht.1)).elim
    · intro ht
      exact (hv ht.1).elim

end Feit.CarterMovingPairStabilizerR15
