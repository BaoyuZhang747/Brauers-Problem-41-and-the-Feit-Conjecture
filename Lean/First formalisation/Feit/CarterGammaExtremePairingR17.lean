import Feit.CarterGammaExtremeRayR17

/-! Distinct actual positive extreme Gamma rays have nonpositive cross-coroot
values. The proof uses the actual reflection and finite cone extremality;
no invariant form, simple-system or cone-generation conclusion is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaExtremePairingR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem coroot_nonpos (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hextq : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (r : X ⧸ C.rootSpan J)
    (hextr : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) r)
    (hne : ¬ ∃ s : ℚ, 0 < s ∧ r = s • q) :
    coroot C hBN hroot hgeo longest J rho q hq r ≤ 0 := by
  by_contra hn
  let c := coroot C hBN hroot hgeo longest J rho q hq r
  have hc : 0 < c := lt_of_not_ge hn
  let z := action C hBN hroot hgeo longest J rho q hq r
  have hz : z ∈ positiveRelativeGamma C hgeo longest J rho :=
    CarterGammaExtremeRayR17.positive_of_not_same_ray
      C hBN hroot hgeo longest J hJ rho q hq hextq r hextr.1 hne
  have hsum : (∑ i : Fin 2, (![1, c] : Fin 2 → ℚ) i •
      (![z, q] : Fin 2 → X ⧸ C.rootSpan J) i) = r := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_smul]
    dsimp only [z]
    rw [action_eq_reflection C hBN hroot hgeo longest J rho q hq,
      Module.reflection_apply]
    exact sub_add_cancel r (c • q)
  have hm : ∀ i : Fin 2, (![z, q] : Fin 2 → X ⧸ C.rootSpan J) i ∈
      positiveRelativeGamma C hgeo longest J rho := by
    intro i
    fin_cases i
    · simpa using hz
    · simpa using hextq.1
  have hp : ∀ i : Fin 2, 0 ≤ (![1, c] : Fin 2 → ℚ) i := by
    intro i
    fin_cases i
    · norm_num
    · simpa using hc.le
  have hc1 : 0 < (![1, c] : Fin 2 → ℚ) 1 := by simpa using hc
  obtain ⟨s, hs, he⟩ := hextr.2 2 ![z, q] ![1, c] hm hp hsum 1 hc1
  change q = s • r at he
  apply hne
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  rw [he, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

end Feit.CarterGammaExtremePairingR17
