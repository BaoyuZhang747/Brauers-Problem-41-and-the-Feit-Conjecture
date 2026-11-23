import Feit.InvolutionWordLengthR17

/-! Actual minimum words for the original Gamma reflection subgroup, using
the constructed extreme generators and their already proved generation. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaWordMinimumR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaReflectionGenerationR17
open CarterGammaSimpleFamilyR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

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

def simple (q : T) : D.W := chosenWeyl C hBN hroot hgeo longest J rho q (hT q q.property)

theorem simple_square (q : T) :
    simple C hBN hroot hgeo longest J rho T hT q *
      simple C hBN hroot hgeo longest J rho T hT q = 1 := by
  simpa only [simple, pow_two] using
    (chosen_spec C hBN hroot hgeo longest J rho q (hT q q.property)).1

theorem generated_eq :
    InvolutionWordLengthR17.generated (simple C hBN hroot hgeo longest J rho T hT) =
      generatorSubgroup C hBN hroot hgeo longest J rho T := by
  apply congrArg Subgroup.closure
  ext w
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, q.property, hT q q.property, rfl⟩
  · rintro ⟨q, hqT, hq, rfl⟩
    exact ⟨⟨q, hqT⟩, rfl⟩

include hJ in
theorem exists_minimal_word
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
    (w : D.W) (hw : w ∈ reflectionSubgroup C hBN hroot hgeo longest J rho) :
    ∃ word : List T,
      InvolutionWordLengthR17.wordProd (simple C hBN hroot hgeo longest J rho T hT) word = w ∧
      ∀ other : List T,
        InvolutionWordLengthR17.wordProd (simple C hBN hroot hgeo longest J rho T hT) other = w →
          word.length ≤ other.length := by
  let s := simple C hBN hroot hgeo longest J rho T hT
  have hs := simple_square C hBN hroot hgeo longest J rho T hT
  have hm : w ∈ InvolutionWordLengthR17.generated s := by
    rw [generated_eq, generatorSubgroup_eq C hBN hroot hgeo longest J hJ rho T hT hext hgen]
    exact hw
  let v : InvolutionWordLengthR17.generated s := ⟨w, hm⟩
  obtain ⟨word, he, hn⟩ := InvolutionWordLengthR17.exists_reduced s hs v
  refine ⟨word, congrArg Subtype.val he, ?_⟩
  intro other hother
  have hv : InvolutionWordLengthR17.wordElement s other = v := Subtype.ext hother
  rw [hn, ← hv]
  exact InvolutionWordLengthR17.length_word_le s hs other

end Feit.CarterGammaWordMinimumR17
