import Feit.CarterFiniteModelNormalizedFixedR17
import Feit.CyclicLiftCarrierCoefficientReturnR14

/-! The one finite whole-source model supplies normalized wall operators before
every coefficient return. Its actual quotient-character law derives lower
commutation, and the same pointwise return fixes the chosen normalized operator. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelSourceFixedR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CyclicLiftFiniteCyclotomicModelR16
open CyclicLiftQuotientR14 (carrier lowerNormal)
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
local notation "ΞK" => FiniteCyclotomicRealisation.representation (M)
local notation "hextK" => lower_restriction phi (C.levi J) n0 ρ Ξ hext hirr hB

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

local notation "Op" => CarterFiniteModelNormalizedFixedR17.operator
  C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest a hK hpair

variable (hproduct : ReducedWordProduct C) {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (ha : a ∈ b.support) (haJ : a ∉ J) (hcusp : Cuspidal C J ρ)
  (hunequal : unequalRankOneDegrees C hgeo b J a hK ρ)

variable (hL : (C.levi J).map phi.toMonoidHom = C.levi J)
  (hn0 : n0 ∈ Subgroup.normalizer (C.levi J : Set G))

include hproduct pin htwo ha haJ hcusp hunequal in
theorem exists_normalized_source_fixed :
    letI := lowerNormal phi (C.levi J) n0 hL hn0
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
        ∀ (γ : K ≃+* K)
          (ν : carrier phi (C.levi J) n0 ⧸
            (CyclicLiftGeometryR14.lower phi (C.levi J)).subgroupOf
              (carrier phi (C.levi J) n0) →* Kˣ)
          (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
          (∀ h x, A (ΞK h x) = (ν (QuotientGroup.mk'
            ((CyclicLiftGeometryR14.lower phi (C.levi J)).subgroupOf
              (carrier phi (C.levi J) n0)) h) : K) • ΞK h (A x)) →
          ∀ E : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
            (∀ f : CP, (E f).val = pointwise (H := G) γ A f.val) →
            ∀ f : CP, E ((@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)) f) = (@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)) (E f) := by
  letI := lowerNormal phi (C.levi J) n0 hL hn0
  have hf := CarterFiniteModelNormalizedFixedR17.exists_normalized_fixed
    C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest a hK hpair
    hproduct pin htwo ha haJ hcusp hunequal
  obtain ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad, hfixed⟩ := hf
  refine ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad, ?_⟩
  intro γ ν A hXi AC hval f
  exact hfixed γ A
    (CyclicLiftCarrierCoefficientReturnR14.lower_commutes
      phi (C.levi J) n0 hL hn0 (ΞK) (ρK) (hextK) ν γ A hXi) AC hval f

end Feit.CarterFiniteModelSourceFixedR17
