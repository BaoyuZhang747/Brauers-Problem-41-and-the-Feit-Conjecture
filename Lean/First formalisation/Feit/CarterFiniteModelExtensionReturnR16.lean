import Feit.CarterFiniteModelCorrectedReturnR16
import Feit.CarterOriginalCoefficientActionR16
import Feit.CyclicAutomorphismSemilinearDataReturnR16

/-! For an already chosen representation with the original induced restriction
and literal corrected generator, the same whole-Xi model supplies its return.
Only the actual normal and generator equations of that same representation
are used. The final original-signature consumer derives both equations. -/
noncomputable section
namespace Feit.CarterFiniteModelExtensionReturnR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftFiniteCyclotomicModelR16

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "M" => model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "ΞK" => FiniteCyclotomicRealisation.representation (M)
local notation "hK" => lower_restriction F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C hgeo J hJ (ρK)
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu

theorem return_of_generator (z : ℚ)
    (E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP)
    (hE : ∀ g, E (SemidirectProduct.inl g) =
      CarterOriginalCoefficientActionR16.induced C hgeo J hJ (ρK) g)
    (hgen : E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
      CarterOriginalCoefficientPeriodR16.corrected C hgeo J hJ (ρK)
        hBN hroot F u hu (ΞK) (hK) z)
    (γ : K ≃+* K)
    (hfield : ∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x)
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ ν : carrier F.phi (C.levi J) (C.representative u) ⧸
        (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u)) →* Kˣ,
      ∃ A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ h x, A (ΞK h x) = (ν (QuotientGroup.mk'
          ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (C.representative u))) h) : K) • ΞK h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise (H := G) γ A f.val) ∧
        ∀ a f, AC (E a f) =
          (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
            r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
            E a (AC f) := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  have hr := CarterFiniteModelCorrectedReturnR16.exists_return
    C hBN hroot hgeo F J hJ u hu ρ hirr Ξ hext hB γ hfield r horder hweyl
  obtain ⟨ν, A, AC, hXi, hval, hright, hD⟩ := hr
  refine ⟨ν, A, AC, hXi, hval, ?_⟩
  intro a f
  exact CyclicAutomorphismSemilinearDataReturnR16.return_of_data F.phi γ AC
    (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
      r horder (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν) E
    (CarterOriginalCoefficientActionR16.induced C hgeo J hJ (ρK))
    (CarterOriginalCoefficientPeriodR16.corrected C hgeo J hJ (ρK)
      hBN hroot F u hu (ΞK) (hK) z) hE hgen hright (hD z) a f

end Feit.CarterFiniteModelExtensionReturnR16
