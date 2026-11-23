import Feit.InvolutionParabolicMinimumR17
import Feit.CarterGammaWordShorteningR17

/-! Actual relative parabolic minimum decompositions. The reduced-sublist
property is proved from the original reflection signs, not supplied here. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaParabolicMinimumR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaLengthSignR17 CarterGammaWordShorteningR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17 InvolutionParabolicMinimumR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "H" => generated s
local notation "R" => reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen

include hJ hext hgen in
theorem exists_minimal_decomposition (U : Set T) (w : H) :
    ∃ v x : H, v ∈ parabolic s U ∧ w = v * x ∧
      (∀ u ∈ parabolic s U, length s hs x ≤ length s hs (u * x)) ∧
      (∀ u ∈ parabolic s U, length s hs (u * x) = length s hs u + length s hs x) :=
  InvolutionParabolicMinimumR17.exists_minimal_decomposition s hs
    (exists_reduced_sublist C hBN hroot hgeo longest J hJ rho T hT hext hgen) U w

include hJ hext hgen in
theorem length_mul_of_minimal (U : Set T) (x : H)
    (hmin : ∀ u ∈ parabolic s U, length s hs x ≤ length s hs (u * x))
    (v : H) (hv : v ∈ parabolic s U) :
    length s hs (v * x) = length s hs v + length s hs x :=
  InvolutionParabolicMinimumR17.length_mul_of_minimal s hs
    (exists_reduced_sublist C hBN hroot hgeo longest J hJ rho T hT hext hgen) U x hmin v hv

theorem left_descent_iff (U : Set T) (x : H)
    (hmin : ∀ u ∈ parabolic s U, length s hs x ≤ length s hs (u * x))
    (v : H) (hv : v ∈ parabolic s U) (i : T) (hi : i ∈ U) :
    length s hs (R i (hT i i.property) * (v * x)) < length s hs (v * x) ↔
      length s hs (R i (hT i i.property) * v) < length s hs v := by
  have he : wordElement s [i] = R i (hT i i.property) := by
    apply Subtype.ext
    simp [wordElement, wordProd, reflectionElement, simple]
  have hiP : R i (hT i i.property) ∈ parabolic s U := by
    rw [← he]
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hleft := length_mul_of_minimal C hBN hroot hgeo longest J hJ rho T hT hext hgen
    U x hmin (R i (hT i i.property) * v) ((parabolic s U).mul_mem hiP hv)
  have hright := length_mul_of_minimal C hBN hroot hgeo longest J hJ rho T hT hext hgen
    U x hmin v hv
  rw [← mul_assoc, hleft, hright]
  omega

end Feit.CarterGammaParabolicMinimumR17
