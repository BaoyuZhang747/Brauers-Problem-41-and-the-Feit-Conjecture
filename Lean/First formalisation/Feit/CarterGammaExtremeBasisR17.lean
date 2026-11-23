import Feit.CarterGammaExtremeGeneratorsR17
import Feit.CarterGammaInvariantFormR17
import Feit.BilinearObtuseIndependenceR17

/-! Actual extreme Gamma generators form a basis of their actual span.
The obtuse-family independence theorem is reused; no ambient spanning or
simple-system input is imposed. Reflection generation remains a later join. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaExtremeBasisR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaInvariantFormR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem linearIndependent_of_cross_nonpos (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hcross : ∀ q ∈ T, ∀ r ∈ T, q ≠ r →
      ∀ hq : q ∈ relativeGamma C hgeo longest J rho,
        coroot C hBN hroot hgeo longest J rho q hq r ≤ 0) :
    LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) := by
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hT q hq
    exact ⟨a, ha.1, he⟩
  let V := rootSpace C hgeo longest J rho
  let v (q : T) : V := rootVector C hgeo longest J rho q (hTall q q.property)
  let B := form C hgeo longest J rho
  have hB : (LinearMap.BilinMap.toQuadraticMap B).PosDef := by
    intro x hx
    exact form_positive C hgeo longest J rho x hx
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest J hJ rho
  let f' : V →ₗ[ℚ] ℚ := f.comp V.subtype
  have hp : ∀ q : T, 0 < f' (v q) := by
    intro q
    exact hf q (hT q q.property)
  have hn : Pairwise fun q r : T => B (v q) (v r) ≤ 0 := by
    intro q r hne
    exact form_nonpos_of_coroot_nonpos C hgeo longest J rho hBN hroot
      q r (hTall q q.property) (hTall r r.property)
      (hcross q q.property r r.property (fun he => hne (Subtype.ext he))
        (hTall q q.property))
  have hli := BilinearObtuseIndependenceR17.linearIndependent_of_pairwise_le_zero B hB f' v hp hn
  change LinearIndependent ℚ (V.subtype ∘ v)
  exact hli.map' V.subtype (by simp)

include hBN hroot hJ in
theorem span_eq_of_generates (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) :
    Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) = rootSpace C hgeo longest J rho := by
  have hpositive : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho,
      r ∈ Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) := by
    intro r hr
    obtain ⟨c, hc, he⟩ := hgen r hr
    rw [← he]
    exact Submodule.sum_mem _ (fun q hq =>
      Submodule.smul_mem _ (c q) (Submodule.subset_span hq))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro q hq
    obtain ⟨a, ha, he⟩ := hT q hq
    exact Submodule.subset_span ⟨a, ha.1, he⟩
  · change Submodule.span ℚ (relativeGamma C hgeo longest J rho) ≤ _
    apply Submodule.span_le.mpr
    intro q hq
    obtain hp | hn := CarterGammaPositivePartitionR16.positive_or_negative
      C hBN hroot hgeo longest J hJ rho q hq
    · exact hpositive q hp
    · change q ∈ Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J))
      simpa only [neg_neg] using
        (Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J))).neg_mem (hpositive (-q) hn)

include hBN hroot hJ in
theorem exists_positive_ray_basis : ∃ T : Finset (X ⧸ C.rootSpan J),
    (∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho) ∧
    LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) ∧
    Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) = rootSpace C hgeo longest J rho ∧
    (∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) ∧
    (∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q) := by
  obtain ⟨T, hT, hgen, hext, hdistinct, hcross⟩ :=
    CarterGammaExtremeGeneratorsR17.exists_extreme_generators
      C hBN hroot hgeo longest J hJ rho
  exact ⟨T, hT, linearIndependent_of_cross_nonpos C hBN hroot hgeo longest J hJ rho T hT hcross,
    span_eq_of_generates C hBN hroot hgeo longest J hJ rho T hT hgen, hgen, hext⟩

end Feit.CarterGammaExtremeBasisR17
