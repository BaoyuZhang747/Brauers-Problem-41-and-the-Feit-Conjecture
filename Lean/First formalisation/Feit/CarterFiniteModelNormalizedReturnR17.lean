import Feit.CarterOriginalModelSourceFixedR17
import Feit.CarterFiniteModelCyclicReturnR16
import Feit.CyclicLiftCarrierCoefficientReturnR14

/-! One original finite model, one normalized standard-wall operator, and one
induced extension are fixed before every coefficient automorphism. The original
character-field condition constructs the SAME nu/A/AC return, and its whole-Xi
law derives lower commutation, so that same AC fixes the normalized operator. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelNormalizedReturnR17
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

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ))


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

def conclusion
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) : Prop :=
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ S : (Module.End K (Fin d → K))ˣ,
    ∃ hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρK (inverseLeviAction (C.levi J) (C.representative w) (hnw) l) v) =
        ρK l ((S : Module.End K (Fin d → K)) v),
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      rankOneCharacter C (hg) b J a hinsert ρ = (fun g => χ g + ψ g) ∧
      ∃ cK : K, cK ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
        let Aop : Module.End K CP := (@SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) cK (Op S hS))
        Aop ^ 2 =
          @SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) ((ψ.degree : K) / (χ.degree : K) - 1) Aop +
          @SMul.smul K (Module.End K CP)
          (LinearMap.instSMul (R := K) (R₂ := K) («M» := CP) (M₂ := CP)
            (σ₁₂ := RingHom.id K) (S := K)) ((ψ.degree : K) / (χ.degree : K)) 1 ∧
        ∃ z : ℚ, 0 < z ∧ z ^ 2 = (Fintype.card k : ℚ) ∧
          ∃ E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP,
            (∀ g, E (SemidirectProduct.inl g) =
              CarterOriginalCoefficientActionR16.induced C (hg) J hJ (ρK) g) ∧
            E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
              CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ (ρK)
                (hBN) (hroot hstruct) F u hu (ΞK) (hK) z ∧
            ∀ γ : K ≃+* K,
              (∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x) →
              ∃ ν : carrier F.phi (C.levi J) (C.representative u) ⧸
                  (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
                    (carrier F.phi (C.levi J) (C.representative u)) →* Kˣ,
                ∃ A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K),
                ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
                  (∀ h x, A (ΞK h x) = (ν (QuotientGroup.mk'
                    ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
                      (carrier F.phi (C.levi J) (C.representative u))) h) : K) • ΞK h (A x)) ∧
                  (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise (H := G) γ A f.val) ∧
                  (∀ g f, AC (E g f) =
                    (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
                      r horder (F.fixes_representatives u)
                      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν
                        (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) g) : K) •
                      E g (AC f)) ∧
                  ∀ f : CP, AC (Aop f) = Aop (AC f)

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive ha haJ hunequal in
theorem exists_normalized_extension_return
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    conclusion C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      a hinsert hpair r horder hweyl hsquare := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  have hf := CarterOriginalModelSourceFixedR17.exists_original_source_fixed
    C hstruct hroot hlevi hproduct htwo hunramified hequal
    F J hJ u hu ρ hirr hcusp Ξ hext hB a ha haJ hinsert hpair hunequal
  let S := Classical.choose hf
  have hs0 := Classical.choose_spec hf
  let hS := Classical.choose hs0
  have hs1 := Classical.choose_spec hs0
  let χ := Classical.choose hs1
  have hs2 := Classical.choose_spec hs1
  let ψ := Classical.choose hs2
  have hψ := Classical.choose_spec hs2
  have hdeg := hψ.1
  have hchar := hψ.2.1
  let cK := Classical.choose hψ.2.2
  have hc := Classical.choose_spec hψ.2.2
  have hcK := hc.1
  have hq := hc.2.1
  have hquad := hc.2.2.1
  have hfixed := hc.2.2.2
  have he := CarterFiniteModelCyclicReturnR16.exists_extension_return
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu ρ hirr hcusp Ξ hext hB hpositive r horder hweyl hsquare
  let z := Classical.choose he
  have hzdata := Classical.choose_spec he
  have hzpos := hzdata.1
  have hz := hzdata.2.1
  let E := Classical.choose hzdata.2.2
  have hEdata := Classical.choose_spec hzdata.2.2
  have hE := hEdata.1
  have hgen := hEdata.2.1
  have hreturn := hEdata.2.2
  refine ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad, z, hzpos, hz, E, hE, hgen, ?_⟩
  intro γ hfield
  have hr := hreturn γ hfield
  let ν := Classical.choose hr
  have hνdata := Classical.choose_spec hr
  let A := Classical.choose hνdata
  have hAdata := Classical.choose_spec hνdata
  let AC := Classical.choose hAdata
  have hACdata := Classical.choose_spec hAdata
  have hXi := hACdata.1
  have hval := hACdata.2.1
  have hret := hACdata.2.2
  refine ⟨ν, A, AC, hXi, hval, hret, ?_⟩
  intro f
  exact hfixed γ ν A hXi AC hval f

end Feit.CarterFiniteModelNormalizedReturnR17
