import Feit.CarterFiniteModelGeneratorComparisonR18
import Feit.CoxeterHeckePresentationR2

/-! Words in the actual K normalization family are compared with the SAME
original complex support generators through one faithful scalar extension
and lower comparison. The original braid equations therefore hold over K. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelWordComparisonR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterGammaCanonicalReflectionR17 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (phi : MulAut G) (n0 : G) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ (carrier phi (C.levi J) n0) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom phi (C.levi J) n0 l) = ρ l)
  (hirr : Representation.IsIrreducible ρ)
  (hB : BrauerRealisationInput (carrier phi (C.levi J) n0))
  (hgeo : LeviGeometry C) (hJ : J ⊆ b.support)

local notation "M" => model phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => lower phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) (ρK)
local notation "e" => Representation.Equiv.symm
  (lowerComparison phi (C.levi J) n0 ρ Ξ hext hirr hB)
local notation "split" => hgeo.full b J hJ
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (split)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp ρ (LeviSplit.projection (split)))

local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J phi n0 ρ Ξ hext hirr hB hgeo hJ
local notation "CCP" => Representation.coindV
  (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp ρ (LeviSplit.projection (split)))

local instance coinducedScalarComm : SMulCommClass K K CP :=
  smulCommClass_self K CP

def operatorMap : Module.End K CP →+* Module.End ℂ CCP := by
  letI : Algebra K (Module.End K CP) := Module.End.instAlgebra K K CP
  exact ((E).conjAlgEquiv ℂ).toRingHom.comp
    (Module.End.baseChangeHom K ℂ CP).toRingHom

theorem operatorMap_injective :
    Function.Injective (operatorMap C J phi n0 ρ Ξ hext hirr hB hgeo hJ) := by
  intro a b h
  have hab : a.baseChange ℂ = b.baseChange ℂ :=
    ((E).conjAlgEquiv ℂ).injective h
  exact LinearMap.baseChangeHom_injective K CP ℂ hab

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (longest : SubsystemLongestChoices C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pinning : SplitFieldPinning C k)
  {ι : Type*} (ray : ι → X ⧸ C.rootSpan J)
  (hΓ : ∀ i, ray i ∈ relativeGamma C hgeo longest J ρ)

local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C J phi n0 ρ Ξ hext hirr hB hgeo hJ
local notation "F" => operatorMap C J phi n0 ρ Ξ hext hirr hB hgeo hJ

variable (t : ι → CarterFiniteModelExtremeDataR18.NormalizationData
    C J phi n0 ρ Ξ hext hirr hB hgeo hJ)
  (ht : ∀ i, CarterFiniteModelExtremeDataR18.Valid
    C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest hJ (ray i) (hΓ i) (t i))
  (A : ι → Representation.IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp ρ (LeviSplit.projection (hgeo.full b J hJ))))
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp ρ (LeviSplit.projection (hgeo.full b J hJ)))))
  (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
    (C.parabolic b J) (MonoidHom.comp ρ (LeviSplit.projection (hgeo.full b J hJ)))
    (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ (ray i) (hΓ i))))
  (parameter : ι → ℚ) (hp : ∀ i, 1 < parameter i)
  (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((parameter i : ℂ) - 1) • (A i).toLinearMap + (parameter i : ℂ) • 1)

include hproduct pinning ht hA hp hquad in
theorem word_matches (w : List ι) :
    F (CoxeterHeckePresentationR2.word (fun i => (t i).2.2.2) w) =
      CoxeterHeckePresentationR2.word (fun i => (A i).toLinearMap) w := by
  have hgen (i : ι) : F (t i).2.2.2 = (A i).toLinearMap :=
    (CarterFiniteModelGeneratorComparisonR18.valid_matches
      C J phi n0 ρ Ξ hext hirr hB hgeo hJ hBN hroot longest hproduct pinning
      (ray i) (hΓ i) (t i) (ht i) (A i) (hA i) (parameter i) (hp i) (hquad i)).1
  induction w with
  | nil => simp only [CoxeterHeckePresentationR2.word_nil, map_one]
  | cons i w ih =>
      rw [CoxeterHeckePresentationR2.word_cons, map_mul, hgen, ih,
        CoxeterHeckePresentationR2.word_cons]

include hproduct pinning ht hA hp hquad in
theorem braid_reflect (matrix : CoxeterMatrix ι)
    (hbraid : ∀ i j,
      CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
          (CoxeterSystem.braidWord matrix i j) =
        CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
          (CoxeterSystem.braidWord matrix j i)) (i j : ι) :
    CoxeterHeckePresentationR2.word (fun k => (t k).2.2.2)
        (CoxeterSystem.braidWord matrix i j) =
      CoxeterHeckePresentationR2.word (fun k => (t k).2.2.2)
        (CoxeterSystem.braidWord matrix j i) := by
  apply operatorMap_injective C J phi n0 ρ Ξ hext hirr hB hgeo hJ
  rw [word_matches C J phi n0 ρ Ξ hext hirr hB hgeo hJ
      hBN hroot longest hproduct pinning ray hΓ t ht A hA parameter hp hquad,
    word_matches C J phi n0 ρ Ξ hext hirr hB hgeo hJ
      hBN hroot longest hproduct pinning ray hΓ t ht A hA parameter hp hquad]
  exact hbraid i j

end Feit.CarterFiniteModelWordComparisonR18
