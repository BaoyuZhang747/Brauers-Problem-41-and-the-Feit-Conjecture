import Feit.CarterGammaPositiveDescentR17
import Feit.FiniteExtremeRayExhaustionR17

/-! Honest cone extremality is equivalent to the actual reflection having
exactly its own positive inversion ray. No raw-vector reducedness, Coxeter
presentation, or inversion clause is built into the extreme-ray predicate. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaExtremeInversionsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaInvariantFormR17
open CarterGammaPositiveDescentR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem coroot_pos_symm (q r : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hr : r ∈ relativeGamma C hgeo longest J rho)
    (h : 0 < coroot C hBN hroot hgeo longest J rho q hq r) :
    0 < coroot C hBN hroot hgeo longest J rho r hr q := by
  have hp := form_positive C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
    (rootVector_ne_zero C hgeo longest J rho q hq)
  have hc := coroot_form C hgeo longest J rho hBN hroot q hq
    (rootVector C hgeo longest J rho r hr)
  change 2 * form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
      (rootVector C hgeo longest J rho r hr) =
    coroot C hBN hroot hgeo longest J rho q hq r *
      form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
        (rootVector C hgeo longest J rho q hq) at hc
  have hqr : 0 < form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
      (rootVector C hgeo longest J rho r hr) := by
    have hm := mul_pos h hp
    linarith
  by_contra! hn
  have hnon := form_nonpos_of_coroot_nonpos C hgeo longest J rho hBN hroot r q hr hq hn
  rw [form_symmetric C hgeo longest J rho] at hnon
  exact (not_lt_of_ge hnon) hqr

include hJ in
theorem inverted_iff_positive_ray (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ positiveRelativeGamma C hgeo longest J rho) :
    action C hBN hroot hgeo longest J rho q hq r ∉
        positiveRelativeGamma C hgeo longest J rho ↔
      ∃ s : ℚ, 0 < s ∧ r = s • q := by
  constructor
  · exact CarterGammaExtremeRayR17.inverted_mem_positive_ray
      C hBN hroot hgeo longest J hJ rho q hq hext r hr
  · rintro ⟨s, hs, he⟩ hpos
    obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
      C hgeo longest J hJ rho
    have hp := hf _ hpos
    have hqp := hf q hext.1
    rw [he, map_smul, action_neg, map_smul, map_neg, smul_eq_mul] at hp
    have hm := mul_pos hs hqp
    nlinarith

include hJ in
theorem extreme_of_singleton_inversion (r : X ⧸ C.rootSpan J)
    (hrall : r ∈ relativeGamma C hgeo longest J rho)
    (hr : r ∈ positiveRelativeGamma C hgeo longest J rho)
    (hsingle : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho,
      action C hBN hroot hgeo longest J rho r hrall q ∉
        positiveRelativeGamma C hgeo longest J rho →
          ∃ s : ℚ, 0 < s ∧ q = s • r) :
    ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) r := by
  obtain ⟨T, hT, hgen, hext, _hdist, _hcross⟩ :=
    CarterGammaExtremeGeneratorsR17.exists_extreme_generators
      C hBN hroot hgeo longest J hJ rho
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hT q hq
    exact ⟨a, ha.1, he⟩
  obtain ⟨q, hq⟩ := exists_positive_coroot C hBN hroot hgeo longest J rho
    T hTall r hrall (hgen r hr)
  have hqext := hext q q.property
  have hc := coroot_pos_symm C hBN hroot hgeo longest J rho
    q r (hTall q q.property) hrall hq
  let z := action C hBN hroot hgeo longest J rho r hrall q
  let c := coroot C hBN hroot hgeo longest J rho r hrall q
  by_cases hz : z ∈ positiveRelativeGamma C hgeo longest J rho
  · have hv : ∀ i : Fin 2, (![z, r] : Fin 2 → X ⧸ C.rootSpan J) i ∈
        positiveRelativeGamma C hgeo longest J rho := by
      intro i
      fin_cases i
      · exact hz
      · exact hr
    have hcoeff : ∀ i : Fin 2, 0 ≤ (![1, c] : Fin 2 → ℚ) i := by
      intro i
      fin_cases i
      · change 0 ≤ (1 : ℚ)
        norm_num
      · exact hc.le
    have hsum : (∑ i : Fin 2, (![1, c] : Fin 2 → ℚ) i •
        (![z, r] : Fin 2 → X ⧸ C.rootSpan J) i) = (q : X ⧸ C.rootSpan J) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_smul]
      change action C hBN hroot hgeo longest J rho r hrall q +
        coroot C hBN hroot hgeo longest J rho r hrall q • r = q
      rw [action_eq_reflection, Module.reflection_apply]
      abel
    have hsame := hqext.2 2 ![z, r] ![1, c] hv hcoeff hsum 1 hc
    change ∃ s : ℚ, 0 < s ∧ r = s • (q : X ⧸ C.rootSpan J) at hsame
    obtain ⟨s, hs, he⟩ := hsame
    exact FiniteExtremeRayExhaustionR17.extreme_of_pos_smul hqext hr hs he
  · obtain ⟨s, hs, he⟩ := hsingle q (hT q q.property) hz
    apply FiniteExtremeRayExhaustionR17.extreme_of_pos_smul hqext hr (inv_pos.mpr hs)
    rw [he, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

include hJ in
theorem extreme_iff_singleton_inversion (r : X ⧸ C.rootSpan J)
    (hrall : r ∈ relativeGamma C hgeo longest J rho)
    (hr : r ∈ positiveRelativeGamma C hgeo longest J rho) :
    ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) r ↔
      ∀ q ∈ positiveRelativeGamma C hgeo longest J rho,
        action C hBN hroot hgeo longest J rho r hrall q ∉
          positiveRelativeGamma C hgeo longest J rho ↔
            ∃ s : ℚ, 0 < s ∧ q = s • r := by
  constructor
  · intro he q hq
    exact inverted_iff_positive_ray C hBN hroot hgeo longest J hJ rho r hrall he q hq
  · intro hi
    apply extreme_of_singleton_inversion C hBN hroot hgeo longest J hJ rho r hrall hr
    intro q hq hn
    exact (hi q hq).mp hn

end Feit.CarterGammaExtremeInversionsR17
