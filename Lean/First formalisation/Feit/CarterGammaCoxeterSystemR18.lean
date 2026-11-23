import Feit.CarterGammaBraidDiamondR18
import Feit.CarterGammaPresentationRecognitionR17

/-! Coxeter recognition for the actual relative reflection subgroup.
The braid-prefix diamond is constructed from actual pair parabolics,
so no exchange, Coxeter presentation, or word-evaluation premise remains. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaCoxeterSystemR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterPresentationR17 CarterGammaSimpleFamilyR17
open InvolutionWordLengthR17 ReducedWordEvaluationR17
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
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "M" => matrix C hBN hroot hgeo longest J rho T hT hlin

theorem abstract_alternating_braid (i j : T) :
    eval (M).simple (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
      eval (M).simple (CoxeterSystem.alternatingWord j i (orderOf (s i * s j))) := by
  change eval (M).simple (CoxeterSystem.alternatingWord i j (M i j)) =
    eval (M).simple (CoxeterSystem.alternatingWord j i (M i j))
  have h := (M).toCoxeterSystem.wordProd_braidWord_eq i j
  change ((CoxeterSystem.alternatingWord i j (M i j)).map (M).toCoxeterSystem.simple).prod =
    ((CoxeterSystem.alternatingWord j i (M j i)).map (M).toCoxeterSystem.simple).prod at h
  rw [CoxeterMatrix.toCoxeterSystem_simple, (M).symmetric j i] at h
  exact h

include hJ hext hgen in
theorem abstract_braidPrefixDiamond : BraidPrefixDiamond s hs (M).simple :=
  CarterGammaBraidDiamondR18.braidPrefixDiamond
    C hBN hroot hgeo longest J hJ rho T hT hext hgen (M).simple
    (fun i j _ => abstract_alternating_braid C hBN hroot hgeo longest J rho T hT hlin i j)

def system : CoxeterSystem M (generated s) :=
  CarterGammaPresentationRecognitionR17.recognizedSystem
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
    (abstract_braidPrefixDiamond C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen)

theorem system_simple (i : T) :
    (system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen).simple i =
      generator C hBN hroot hgeo longest J rho T hT i :=
  CarterGammaPresentationRecognitionR17.recognizedSystem_simple
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
    (abstract_braidPrefixDiamond C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen) i

include hJ in
theorem exists_system :
    ∃ (T : Finset (X ⧸ C.rootSpan J))
      (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
      (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))),
      Nonempty (CoxeterSystem (matrix C hBN hroot hgeo longest J rho T hT hlin)
        (reflectionSubgroup C hBN hroot hgeo longest J rho)) := by
  obtain ⟨T, hpos, hlin, _hspan, hgen, hext, _hsub, _hadapt⟩ :=
    exists_simple_family C hBN hroot hgeo longest J hJ rho
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hpos q hq
    exact ⟨a, ha.1, he⟩
  refine ⟨T, hTall, hlin, ?_⟩
  rw [← generated_eq_reflectionSubgroup C hBN hroot hgeo longest J rho T hTall hJ hext hgen]
  exact ⟨system C hBN hroot hgeo longest J hJ rho T hTall hlin hext hgen⟩

end Feit.CarterGammaCoxeterSystemR18
