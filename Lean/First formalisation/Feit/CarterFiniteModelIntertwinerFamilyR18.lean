import Feit.CarterFiniteModelCommutantR18
import Feit.CarterFiniteModelWordComparisonR18
import Feit.HeckeEvaluationAlgebraR18

/-! The already chosen whole-Xi normalization family gives actual K
self-intertwiners with its SAME underlying operators, parameters, braid
relations and natural comparison to the given original family. -/
noncomputable section
open scoped TensorProduct Classical
open Representation
namespace Feit.CarterFiniteModelIntertwinerFamilyR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

private theorem factor_relation_of_eq
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B T : Module.End K V) (p q : ℚ) (hB : B = T) (hp : q = p)
    (hT : T ^ 2 = ((q : K) - 1) • T + (q : K) • 1) :
    (B - algebraMap K (Module.End K V) (p : K)) * (B + 1) = 0 := by
  subst B
  subst q
  exact HeckeEvaluationAlgebraR18.quadratic_relation T (p : K)
    (by simpa only [pow_two] using hT)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (phi : MulAut G) (n0 : G) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier phi (C.levi J) n0) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom phi (C.levi J) n0 l) = rho l)
  (hirr : Representation.IsIrreducible rho)
  (hB : BrauerRealisationInput (carrier phi (C.levi J) n0))
  (hgeo : LeviGeometry C) (hJ : J ⊆ b.support)

local notation "M" => model phi (C.levi J) n0 rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "rhoK" => lower phi (C.levi J) n0 rho Xi hext hirr hB
local notation "split" => hgeo.full b J hJ
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (split)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (split)))
local notation "CPK" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (split)))
local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C J phi n0 rho Xi hext hirr hB hgeo hJ
local notation "comparison" => CarterFiniteModelCommutantR18.comparison
  C J phi n0 rho Xi hext hirr hB hgeo hJ

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (longest : SubsystemLongestChoices C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {ι : Type*} (ray : ι → X ⧸ C.rootSpan J)
  (hGamma : ∀ i, ray i ∈ relativeGamma C hgeo longest J rho)
  (t : ι → CarterFiniteModelExtremeDataR18.NormalizationData
    C J phi n0 rho Xi hext hirr hB hgeo hJ)
  (ht : ∀ i, CarterFiniteModelExtremeDataR18.Valid
    C J phi n0 rho Xi hext hirr hB hBN hroot hgeo longest hJ (ray i) (hGamma i) (t i))
  (A : ι → IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho (LeviSplit.projection (hgeo.full b J hJ))))
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho (LeviSplit.projection (hgeo.full b J hJ)))))
  (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
    (C.parabolic b J) (MonoidHom.comp rho (LeviSplit.projection (hgeo.full b J hJ)))
    (C.representative (chosenWeyl C hBN hroot hgeo longest J rho (ray i) (hGamma i))))
  (parameter : ι → ℚ) (hp : ∀ i, 1 < parameter i)
  (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((parameter i : ℂ) - 1) • (A i).toLinearMap + (parameter i : ℂ) • 1)
  (matrix : CoxeterMatrix ι)
  (hbraid : ∀ i j,
    CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
        (CoxeterSystem.braidWord matrix i j) =
      CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
        (CoxeterSystem.braidWord matrix j i))

include hproduct pin ht hA hp hquad hbraid in
theorem exists_intertwiner_family :
    letI : SMulCommClass K K CPK := smulCommClass_self K CPK
    letI : Algebra K (Module.End K CPK) := Module.End.instAlgebra K K CPK
    ∃ B : ι → IntertwiningMap (RK) (RK),
      (∀ i, (B i).toLinearMap = (t i).2.2.2) ∧
      (∀ i, comparison (1 ⊗ₜ[K] B i) = A i) ∧
      (∀ i, (t i).2.2.1 = parameter i) ∧
      (∀ i, ((B i).toLinearMap -
          algebraMap K (Module.End K CPK) (parameter i : K)) *
          ((B i).toLinearMap + 1) = 0) ∧
      (∀ i j,
        CoxeterHeckePresentationR2.word (fun k => (B k).toLinearMap)
            (CoxeterSystem.braidWord matrix i j) =
          CoxeterHeckePresentationR2.word (fun k => (B k).toLinearMap)
            (CoxeterSystem.braidWord matrix j i)) := by
  letI : SMulCommClass K K CPK := smulCommClass_self K CPK
  letI : Algebra K (Module.End K CPK) := Module.End.instAlgebra K K CPK
  have hex (i : ι) := CarterFiniteModelCommutantR18.exists_matching_intertwiner
    C J phi n0 rho Xi hext hirr hB hgeo hJ hBN hroot longest hproduct pin
    (ray i) (hGamma i) (t i) (ht i) (A i) (hA i) (parameter i) (hp i) (hquad i)
  choose B hBT hcompare hparameter using hex
  refine ⟨B, hBT, hcompare, hparameter, ?_, ?_⟩
  · intro i
    have hquadratic := (Classical.choose_spec (ht i).2).2.2.2.1
    exact factor_relation_of_eq (B i).toLinearMap (t i).2.2.2
      (parameter i) (t i).2.2.1 (hBT i) (hparameter i) hquadratic
  · intro i j
    have hb := CarterFiniteModelWordComparisonR18.braid_reflect
      C J phi n0 rho Xi hext hirr hB hgeo hJ hBN hroot longest hproduct pin
      ray hGamma t ht A hA parameter hp hquad matrix hbraid i j
    simpa only [hBT] using hb

end Feit.CarterFiniteModelIntertwinerFamilyR18
