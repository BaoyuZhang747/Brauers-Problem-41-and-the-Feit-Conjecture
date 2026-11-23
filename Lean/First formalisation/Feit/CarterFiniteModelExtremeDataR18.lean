import Feit.CarterExtremeNormalizedFixedR17
import Feit.CarterFiniteModelGammaR18

/-! Actual normalization data for an original extreme ray on the ONE whole-Xi
finite model. The mapped canonical reflection equals the original one. The
unit, scalar, rational parameter and operator precede every coefficient return. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelExtremeDataR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterGammaCanonicalReflectionR17 CyclicLiftFiniteCyclotomicModelR16
open CyclicLiftQuotientR14 (carrier)
open CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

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
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (hJ : J ⊆ b.support)
  (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J ρ)

local notation "M" => model phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) (ρK)
local notation "hqK" => CarterFiniteModelGammaR18.mapped_mem
  C J phi n0 ρ Ξ hext hirr hB hgeo longest q hq
local notation "wK" => chosenWeyl C hBN hroot hgeo longest J (ρC) q (hqK)
local notation "w" => chosenWeyl C hBN hroot hgeo longest J ρ q hq
local notation "hnK" => CarterSourceFieldCharacterR15.representative_normalizes
  C hBN hroot J (wK) (And.left (chosen_pair C hBN hroot hgeo longest J (ρC) q (hqK)))
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (hgeo.full b J hJ)))
local instance coinducedScalarComm : SMulCommClass K K CP :=
  smulCommClass_self K CP

def NormalizationData :=
  (Module.End K (Fin d → K))ˣ × K × ℚ × Module.End K CP

local notation "ND" => NormalizationData C J phi n0 ρ Ξ hext hirr hB hgeo hJ
local notation "Op" => CarterExtremePositiveNormalizationOverR17.ambient
  C hBN hroot hgeo longest J hJ (ρK) q (hqK)

def Valid (t : ND) : Prop :=
  (wK) = (w) ∧
  ∃ hS : ∀ (l : C.levi J) (x : Fin d → K), (t.1 : Module.End K (Fin d → K))
      (ρK (inverseLeviAction (C.levi J) (C.representative (wK)) (hnK) l) x) =
        ρK l ((t.1 : Module.End K (Fin d → K)) x),
    t.2.1 ≠ 0 ∧ 1 < t.2.2.1 ∧
    t.2.2.2 = @SMul.smul K (Module.End K CP)
      (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
        (σ₁₂ := RingHom.id K) (S := K)) t.2.1 (Op t.1 hS) ∧
    t.2.2.2 ^ 2 =
      @SMul.smul K (Module.End K CP)
        (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
          (σ₁₂ := RingHom.id K) (S := K)) ((t.2.2.1 : K) - 1) t.2.2.2 +
      @SMul.smul K (Module.End K CP)
        (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
          (σ₁₂ := RingHom.id K) (S := K)) (t.2.2.1 : K) 1 ∧
    ∀ (γ : K ≃+* K) (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
      (∀ (l : C.levi J) (x : Fin d → K), A (ρK l x) = ρK l (A x)) →
      ∀ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ f : CP, (AC f).val = pointwise (H := G) γ A f.val) →
        ∀ f : CP, AC (t.2.2.2 f) = t.2.2.2 (AC f)

variable (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hcusp : Cuspidal C J ρ)
  (hextreme : PositiveExtremeRayR17.ExtremePositiveRay
    (positiveRelativeGamma C hgeo longest J ρ) q)

include hproduct hcomm hG1 hG2 pin htwo hunramified hequal hcusp hextreme in
theorem exists_valid (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    ∃ t : ND, Valid C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest hJ q hq t := by
  letI : Representation.IsIrreducible ρC :=
    lower_absolutely_irreducible phi (C.levi J) n0 ρ Ξ hext hirr hB
  have hc := CarterCyclotomicModelDataR16.model_cuspidal
    C J phi n0 ρ Ξ hext hirr hB hcusp
  have he := CarterFiniteModelGammaR18.mapped_extreme
    C J phi n0 ρ Ξ hext hirr hB hgeo longest q hextreme
  obtain ⟨S, hS, cK, hcK, parameter, hparameter, hquad, hfixed⟩ :=
    CarterExtremeNormalizedFixedR17.exists_normalized_fixed
      C hBN hroot hgeo longest J hJ (ρK) q (hqK)
      hproduct hcomm hG1 hG2 pin htwo hunramified hequal hc he z hz
  let Aop : Module.End K CP := @SMul.smul K (Module.End K CP)
    (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
      (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)
  refine ⟨⟨S, cK, parameter, Aop⟩, ?_, hS, hcK, hparameter, rfl, hquad, hfixed⟩
  exact CarterFiniteModelGammaR18.chosenWeyl_eq
    C J phi n0 ρ Ξ hext hirr hB hgeo longest hBN hroot hJ q hq

theorem valid_fixed (t : ND)
    (ht : Valid C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest hJ q hq t) :
    ∀ (γ : K ≃+* K) (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
      (∀ (l : C.levi J) (x : Fin d → K), A (ρK l x) = ρK l (A x)) →
      ∀ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ f : CP, (AC f).val = pointwise (H := G) γ A f.val) →
        ∀ f : CP, AC (t.2.2.2 f) = t.2.2.2 (AC f) := by
  obtain ⟨hw, hS, hc, hparameter, heq, hquad, hfixed⟩ := ht
  exact hfixed

end Feit.CarterFiniteModelExtremeDataR18
