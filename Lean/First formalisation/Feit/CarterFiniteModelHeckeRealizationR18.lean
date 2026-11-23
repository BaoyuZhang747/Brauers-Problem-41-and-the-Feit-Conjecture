import Feit.CarterFiniteModelIntertwinerFamilyR18
import Feit.HeckeIntertwinerScalarDescentR18

/-! The SAME whole-Xi model and normalization family descend the given
complex realization to K through the actual natural commutant comparison.
The generator values and complete scalar-extension square are retained. -/
noncomputable section
open scoped TensorProduct Classical
open Representation
namespace Feit.CarterFiniteModelHeckeRealizationR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

private theorem realization_of_family
    (K : Type*) [Field K] [Algebra K ℂ]
    {ι G V : Type*} [Monoid G] [AddCommGroup V] [Module K V]
    (matrix : CoxeterMatrix ι) (parameter stored : ι → ℚ)
    (rhoK : Representation K G V) (T : ι → Module.End K V)
    {Z : Type*} [Semiring Z] [Algebra ℂ Z]
    (A : ι → Z)
    (comparison : ℂ ⊗[K] IntertwiningMap rhoK rhoK ≃ₐ[ℂ] Z)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ matrix
      (fun i => algebraMap K ℂ (parameter i : K)) ≃ₐ[ℂ] Z)
    (hfamily : ∃ B : ι → IntertwiningMap rhoK rhoK,
      (∀ i, (B i).toLinearMap = T i) ∧
      (∀ i, comparison (1 ⊗ₜ[K] B i) = A i) ∧
      (∀ i, stored i = parameter i) ∧
      (∀ i, ((B i).toLinearMap -
        algebraMap K (Module.End K V) (parameter i : K)) *
        ((B i).toLinearMap + 1) = 0) ∧
      (∀ i j,
        CoxeterHeckePresentationR2.word (fun k => (B k).toLinearMap)
          (CoxeterSystem.braidWord matrix i j) =
        CoxeterHeckePresentationR2.word (fun k => (B k).toLinearMap)
          (CoxeterSystem.braidWord matrix j i)))
    (hPhi : ∀ i, Phi (CoxeterHeckePresentationR2.generator ℂ matrix
      (fun j => algebraMap K ℂ (parameter j : K)) i) = A i) :
    ∃ Psi : CoxeterHeckePresentationR2.Algebra K matrix
        (fun i => (parameter i : K)) ≃ₐ[K] IntertwiningMap rhoK rhoK,
      (∀ i, stored i = parameter i) ∧
      (∀ i, (Psi (CoxeterHeckePresentationR2.generator K matrix
        (fun j => (parameter j : K)) i)).toLinearMap = T i) ∧
      (∀ z : ℂ ⊗[K] CoxeterHeckePresentationR2.Algebra K matrix
        (fun i => (parameter i : K)),
        comparison (Psi.toLinearMap.baseChange ℂ z) =
          Phi (HeckeScalarExtensionR18.scalarExtension K ℂ matrix
            (fun i => (parameter i : K)) z)) := by
  obtain ⟨B, hBT, hcompare, hparameter, hquadratic, hrelations⟩ := hfamily
  have hgen (i : ι) :
      comparison (1 ⊗ₜ[K] B i) =
        Phi (CoxeterHeckePresentationR2.generator ℂ matrix
          (fun j => algebraMap K ℂ (parameter j : K)) i) :=
    (hcompare i).trans (hPhi i).symm
  let Psi := HeckeIntertwinerScalarDescentR18.descendedEquiv
    K matrix (fun i => (parameter i : K)) rhoK B hquadratic hrelations
    ℂ comparison Phi hgen
  refine ⟨Psi, hparameter, ?_, ?_⟩
  · intro i
    have hi := HeckeIntertwinerScalarDescentR18.descendedEquiv_generator
      K matrix (fun j => (parameter j : K)) rhoK B hquadratic hrelations
      ℂ comparison Phi hgen i
    exact (congrArg (fun S : IntertwiningMap rhoK rhoK => S.toLinearMap) hi).trans
      (hBT i)
  · intro z
    exact HeckeIntertwinerScalarDescentR18.scalarExtension_square
      K matrix (fun i => (parameter i : K)) rhoK B hquadratic hrelations
      ℂ comparison Phi hgen z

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


local notation "qK" => (fun i : ι => (parameter i : K))
local notation "qC" => (fun i : ι => algebraMap K ℂ (parameter i : K))

variable
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ matrix
      (fun i => algebraMap
        (FiniteCyclotomicRealisation.field (model phi (C.levi J) n0 rho Xi hext hirr hB))
        ℂ (parameter i : FiniteCyclotomicRealisation.field
          (model phi (C.levi J) n0 rho Xi hext hirr hB))) ≃ₐ[ℂ]
    IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho (LeviSplit.projection (hgeo.full b J hJ))))
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho (LeviSplit.projection (hgeo.full b J hJ)))))
  (hPhi : ∀ i, Phi (CoxeterHeckePresentationR2.generator ℂ matrix
    (fun j => algebraMap
      (FiniteCyclotomicRealisation.field (model phi (C.levi J) n0 rho Xi hext hirr hB))
      ℂ (parameter j : FiniteCyclotomicRealisation.field
        (model phi (C.levi J) n0 rho Xi hext hirr hB))) i) = A i)

include hproduct pin ht hA hp hquad hbraid hPhi in
theorem exists_model_realization :
    ∃ Psi : CoxeterHeckePresentationR2.Algebra K matrix qK ≃ₐ[K]
        IntertwiningMap (RK) (RK),
      (∀ i, (t i).2.2.1 = parameter i) ∧
      (∀ i, (Psi (CoxeterHeckePresentationR2.generator K matrix qK i)).toLinearMap =
        (t i).2.2.2) ∧
      (∀ z : ℂ ⊗[K] CoxeterHeckePresentationR2.Algebra K matrix qK,
        comparison (Psi.toLinearMap.baseChange ℂ z) =
          Phi (HeckeScalarExtensionR18.scalarExtension K ℂ matrix qK z)) := by
  letI : SMulCommClass K K CPK := smulCommClass_self K CPK
  letI : Algebra K (Module.End K CPK) := Module.End.instAlgebra K K CPK
  have hfamily := CarterFiniteModelIntertwinerFamilyR18.exists_intertwiner_family
    C J phi n0 rho Xi hext hirr hB hgeo hJ hBN hroot longest hproduct pin
    ray hGamma t ht A hA parameter hp hquad matrix hbraid
  exact realization_of_family K matrix parameter (fun i => (t i).2.2.1)
    (RK) (fun i => (t i).2.2.2) A comparison Phi hfamily hPhi

end Feit.CarterFiniteModelHeckeRealizationR18
