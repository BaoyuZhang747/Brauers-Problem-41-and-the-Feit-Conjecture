import Feit.CarterOriginalModelSourceFixedR17

/-! Actual standard-wall normalization data on the one original finite model.
The unit, two constituents, scalar and normalized operator are chosen together.
Their source-law fixedness is retained before choosing an ambient extension. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalStandardWallDataR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CyclicLiftFiniteCyclotomicModelR16
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ) (hcusp : Cuspidal C J ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "M" => model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "ΞK" => FiniteCyclotomicRealisation.representation (M)
local notation "hK" => lower_restriction F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (ρK)
local instance coinducedScalarComm : SMulCommClass K K CP :=
  smulCommClass_self K CP

local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu


def NormalizationData (a : I) :=
  (Module.End K (Fin d → K))ˣ × Irr (C.levi (insert a J)) ×
    Irr (C.levi (insert a J)) × K × Module.End K CP

variable (a : I) (ha : a ∈ b.support) (haJ : a ∉ J)
  (hinsert : insert a J ⊆ b.support)
  (hpair : pairStabilizes C J ρ
    (standardWall C (standardLongest C (allBaseChoices C)) J a))
  (hunequal : unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi)
    b J a hinsert ρ)

local notation "longest" => standardLongest C (allBaseChoices C)
local notation "w" => standardWall C (longest) J a
local notation "hnw" => CarterPairCoefficientR15.representative_mem_normalizer
  C (hBN) (hroot hstruct) J ρ w hpair
local notation "Op" => CarterFiniteModelNormalizedFixedR17.operator
  C J F.phi (C.representative u) ρ Ξ hext hirr hB
  (hBN) (hroot hstruct) (hg) (longest) a hinsert hpair
local notation "ND" => NormalizationData C hstruct hroot hlevi F J hJ u ρ hirr Ξ hext hB a

def Valid (t : ND) : Prop :=
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  let S := t.1
  let χ := t.2.1
  let ψ := t.2.2.1
  let cK := t.2.2.2.1
  let Aop := t.2.2.2.2
  ∃ hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρK (inverseLeviAction (C.levi J) (C.representative w) (hnw) l) v) =
        ρK l ((S : Module.End K (Fin d → K)) v),
    χ.degree < ψ.degree ∧
    rankOneCharacter C (hg) b J a hinsert ρ = (fun g => χ g + ψ g) ∧
    cK ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
    Aop = @SMul.smul K (Module.End K CP)
      (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
        (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS) ∧
    Aop ^ 2 =
      @SMul.smul K (Module.End K CP)
        (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
          (σ₁₂ := RingHom.id K) (S := K)) ((ψ.degree : K) / (χ.degree : K) - 1) Aop +
      @SMul.smul K (Module.End K CP)
        (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
          (σ₁₂ := RingHom.id K) (S := K)) ((ψ.degree : K) / (χ.degree : K)) 1 ∧
    ∀ (γ : K ≃+* K)
      (ν : carrier F.phi (C.levi J) (C.representative u) ⧸
        (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u)) →* Kˣ)
      (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
      (∀ h x, A (ΞK h x) = (ν (QuotientGroup.mk'
        ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u))) h) : K) • ΞK h (A x)) →
      ∀ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise (H := G) γ A f.val) →
        ∀ f : CP, AC (Aop f) = Aop (AC f)

include hproduct htwo hunramified hequal hcusp ha haJ hunequal in
theorem exists_valid :
    ∃ t : ND, Valid C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB a hinsert hpair t := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  obtain ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad, hfixed⟩ :=
    CarterOriginalModelSourceFixedR17.exists_original_source_fixed
      C hstruct hroot hlevi hproduct htwo hunramified hequal
      F J hJ u hu ρ hirr hcusp Ξ hext hB a ha haJ hinsert hpair hunequal
  let Aop : Module.End K CP := @SMul.smul K (Module.End K CP)
    (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
      (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS)
  exact ⟨⟨S, χ, ψ, cK, Aop⟩, hS, hdeg, hchar, hcK, hq, rfl, hquad, hfixed⟩

theorem valid_fixed (t : ND)
    (ht : Valid C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB a hinsert hpair t) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∀ (γ : K ≃+* K)
      (ν : carrier F.phi (C.levi J) (C.representative u) ⧸
        (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u)) →* Kˣ)
      (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
      (∀ h x, A (ΞK h x) = (ν (QuotientGroup.mk'
        ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u))) h) : K) • ΞK h (A x)) →
      ∀ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise (H := G) γ A f.val) →
        ∀ f : CP, AC (t.2.2.2.2 f) = t.2.2.2.2 (AC f) := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  obtain ⟨hS, hdeg, hchar, hcK, hq, heq, hquad, hfixed⟩ := ht
  exact hfixed

end Feit.CarterOriginalStandardWallDataR17
