import Feit.CarterStandardNormalizedFixedR17
import Feit.CarterCyclotomicModelDataR16

/-! Normalize an original standard wall in the ONE finite model of the chosen
whole Xi. Original pair, cuspidality and degree data transfer through its actual
lower comparison. The same unit and scalar precede every coefficient return. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelNormalizedFixedR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CyclicLiftFiniteCyclotomicModelR16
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

local notation "M" => model phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) (ρK)

theorem mapped_pair (w : D.W) (hpair : pairStabilizes C J ρ w) :
    pairStabilizes C J ρC w := by
  apply (CarterGammaCharacterR15.pairStabilizes_iff C J ρ ρC
    (fun l => congrFun (Representation.char_iso
      (lowerComparison phi (C.levi J) n0 ρ Ξ hext hirr hB)) l) w).mp
  exact hpair

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : StandardLongestChoices C)
  (a : I) (hK : insert a J ⊆ b.support)
  (hpair : pairStabilizes C J ρ (standardWall C longest J a))

local notation "w" => standardWall C longest J a
local notation "n" => C.representative w
local notation "hn" => CarterPairCoefficientR15.representative_mem_normalizer
  C hBN hroot J ρ w hpair
local notation "hJ" => (fun _ hi => hK (Finset.mem_insert_of_mem hi))
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (hgeo.full b J hJ)))
local instance coinducedScalarComm : SMulCommClass K K CP :=
  smulCommClass_self K CP

local notation "hp" => mapped_pair C J phi n0 ρ Ξ hext hirr hB w hpair

def operator (S : (Module.End K (Fin d → K))ˣ)
    (hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρK (inverseLeviAction (C.levi J) n hn l) v) = ρK l ((S : Module.End K (Fin d → K)) v)) :
    Module.End K CP := by
  letI : Representation.IsIrreducible ρC :=
    lower_absolutely_irreducible phi (C.levi J) n0 ρ Ξ hext hirr hB
  exact CarterPositiveNormalizationOverR16.ambient
    C hBN hroot hgeo longest J a hK (ρK) (hp) S hS

local notation "Op" => operator C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest a hK hpair

variable (hproduct : ReducedWordProduct C) {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (ha : a ∈ b.support) (haJ : a ∉ J) (hcusp : Cuspidal C J ρ)
  (hunequal : unequalRankOneDegrees C hgeo b J a hK ρ)

include hproduct pin htwo ha haJ hcusp hunequal in
theorem exists_normalized_fixed :
    ∃ S : (Module.End K (Fin d → K))ˣ,
    ∃ hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρK (inverseLeviAction (C.levi J) n hn l) v) = ρK l ((S : Module.End K (Fin d → K)) v),
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      rankOneCharacter C hgeo b J a hK ρ = (fun g => χ g + ψ g) ∧
      ∃ cK : K, cK ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
        (@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)) ^ 2 =
          @SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) ((ψ.degree : K) / (χ.degree : K) - 1) (@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)) +
          @SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) ((ψ.degree : K) / (χ.degree : K)) 1 ∧
        ∀ (γ : K ≃+* K) (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
          (∀ (l : C.levi J) (v : Fin d → K), A (ρK l v) = ρK l (A v)) →
          ∀ E : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
            (∀ f : CP, (E f).val = pointwise (H := G) γ A f.val) →
            ∀ f : CP, E ((@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)) f) = (@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)) (E f) := by
  letI : Representation.IsIrreducible ρC :=
    lower_absolutely_irreducible phi (C.levi J) n0 ρ Ξ hext hirr hB
  have hχ : ∀ l : C.levi J, ρ.character l = (ρC).character l :=
    fun l => congrFun (Representation.char_iso
      (lowerComparison phi (C.levi J) n0 ρ Ξ hext hirr hB)) l
  have hc := CarterCyclotomicModelDataR16.model_cuspidal
    C J phi n0 ρ Ξ hext hirr hB hcusp
  have hu := (CarterGammaCharacterR15.unequalRankOneDegrees_iff
    C hgeo J ρ ρC hχ b a hK).mp hunequal
  have hf := CarterStandardNormalizedFixedR17.exists_normalized_fixed
    C hBN hroot hgeo longest J a hK (ρK) (hp)
    hproduct pin htwo ha haJ hc hu
  obtain ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad, hfixed⟩ := hf
  refine ⟨S, hS, χ, ψ, hdeg, ?_, cK, hcK, hq, hquad, ?_⟩
  · exact (CarterGammaCharacterR15.rankOneCharacter_eq C hgeo J ρ ρC hχ b a hK).trans hchar
  · intro γ A hA E hE f
    exact hfixed γ A hA E hE f

end Feit.CarterFiniteModelNormalizedFixedR17
