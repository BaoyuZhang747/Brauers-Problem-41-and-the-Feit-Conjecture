import Feit.CarterOriginalStandardWallDataR17
import Feit.CarterFiniteModelCyclicReturnR16
import Feit.CyclicLiftCarrierCoefficientReturnR14

/-! All eligible original standard-wall normalizations are chosen first.
One ambient extension is then chosen, and each coefficient automorphism has
one nu/A/AC return that fixes every member of that same family. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelStandardFamilyReturnR17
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


def EligibleWall :=
  {a : I // a ∈ b.support ∧ a ∉ J ∧
    ∃ hi : insert a J ⊆ b.support,
      pairStabilizes C J ρ (standardWall C (standardLongest C (allBaseChoices C)) J a) ∧
      unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi) b J a hi ρ}

local notation "Wall" => EligibleWall C hstruct hroot hlevi J ρ
local notation "ND" => CarterOriginalStandardWallDataR17.NormalizationData
  C hstruct hroot hlevi F J hJ u ρ hirr Ξ hext hB

include hJ in
theorem eligible_insert (a : Wall) : insert a.val J ⊆ b.support :=
  Finset.insert_subset_iff.mpr ⟨a.property.1, hJ⟩

theorem eligible_pair (a : Wall) :
    pairStabilizes C J ρ
      (standardWall C (standardLongest C (allBaseChoices C)) J a.val) := by
  obtain ⟨hi, hp, hd⟩ := a.property.2.2
  exact hp

theorem eligible_unequal (a : Wall) :
    unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi)
      b J a.val (eligible_insert C hstruct hroot hlevi J hJ ρ a) ρ := by
  obtain ⟨hi, hp, hd⟩ := a.property.2.2
  exact hd

local notation "Valid" => fun (a : Wall) (t : ND (Subtype.val a)) =>
  CarterOriginalStandardWallDataR17.Valid C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    (Subtype.val a) (eligible_insert C hstruct hroot hlevi J hJ ρ a)
    (eligible_pair C hstruct hroot hlevi J ρ a) t

def conclusion (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) : Prop :=
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ data : (a : Wall) → ND a.val,
      (∀ a, Valid a (data a)) ∧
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
                ∀ (a : Wall) (f : CP), AC ((data a).2.2.2.2 f) = (data a).2.2.2.2 (AC f)

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive in
theorem exists_simultaneous_normalized_return
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    conclusion C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      r horder hweyl hsquare := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  have hall : ∀ a : Wall, ∃ t : ND a.val, Valid a t := by
    intro a
    exact CarterOriginalStandardWallDataR17.exists_valid
      C hstruct hroot hlevi hproduct htwo hunramified hequal
      F J hJ u hu ρ hirr hcusp Ξ hext hB
      a.val a.property.1 a.property.2.1
      (eligible_insert C hstruct hroot hlevi J hJ ρ a)
      (eligible_pair C hstruct hroot hlevi J ρ a)
      (eligible_unequal C hstruct hroot hlevi J hJ ρ a)
  choose data hdata using hall
  have he := CarterFiniteModelCyclicReturnR16.exists_extension_return
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu ρ hirr hcusp Ξ hext hB hpositive r horder hweyl hsquare
  obtain ⟨z, hzpos, hz, E, hE, hgen, hreturn⟩ := he
  refine ⟨data, hdata, z, hzpos, hz, E, hE, hgen, ?_⟩
  intro γ hfield
  obtain ⟨ν, A, AC, hXi, hval, hret⟩ := hreturn γ hfield
  refine ⟨ν, A, AC, hXi, hval, hret, ?_⟩
  intro a f
  exact CarterOriginalStandardWallDataR17.valid_fixed
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    a.val (eligible_insert C hstruct hroot hlevi J hJ ρ a)
    (eligible_pair C hstruct hroot hlevi J ρ a)
    (data a) (hdata a) γ ν A hXi AC hval f

end Feit.CarterFiniteModelStandardFamilyReturnR17
