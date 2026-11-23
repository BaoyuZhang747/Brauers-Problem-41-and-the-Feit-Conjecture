import Feit.CarterOriginalCoefficientPeriodR16
import Feit.CyclicLiftFiniteCyclotomicModelR16
import Feit.CyclicLiftCharacterReturnR15

/-! The original character-field condition gives a semilinear return on ONE
whole-Xi finite cyclotomic model and its actual corrected coinduced operator.
The same lower comparison supplies absolute irreducibility. No automorphism
of the coefficient field is extended to the complex numbers. -/
noncomputable section
namespace Feit.CarterFiniteModelCorrectedReturnR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15
open CarterOriginalCorrectedPeriodR16 (target_subset original_parabolic_map original_radical_map)
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (action lowerHom)
open OriginalCoefficientQuotientReturnR15 (coordinate)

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
    Ξ (lowerHom F.phi (C.levi J) (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "M" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ΞK" => FiniteCyclotomicRealisation.representation (M)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "hK" => CyclicLiftFiniteCyclotomicModelR16.lower_restriction
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C hgeo J hJ (ρK)
local notation "RP" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (CarterOriginalCoefficientPeriodR16.inflated C hgeo J hJ (ρK))
local notation "DK" => CarterOriginalCoefficientPeriodR16.corrected C hgeo J hJ (ρK)
  hBN hroot F u hu (ΞK) (hK)
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu

theorem exists_return (γ : K ≃+* K)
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
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise γ A f.val) ∧
        (∀ g f, AC (RP g f) = RP g (AC f)) ∧
        ∀ z : ℚ, ∀ f : CP, AC (DK z f) =
          (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
            r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν
              (CyclicAutomorphismAmbient.generator F.phi) : K) • DK z (AC f) := by
  letI : Representation.IsIrreducible ρ := hirr
  letI : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) ρ.asModule
  letI : Nontrivial (Fin d → ℂ) := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using
      (Module.finrank_pos : 0 < Module.finrank ℂ (Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : coordinate (LinearEquiv.refl K (Fin d → K)) (ρK) = ρK := by
    apply MonoidHom.ext
    intro l
    apply LinearMap.ext
    intro x
    rfl
  have hAbs : Representation.IsIrreducible
      (coordinateScalarExtension (K).subtype
        (coordinate (LinearEquiv.refl K (Fin d → K)) (ρK))) := by
    rw [he]
    exact CyclicLiftFiniteCyclotomicModelR16.lower_absolutely_irreducible
      F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
  have hfix (l : C.levi J) : γ ((ρK).character l) = (ρK).character l := by
    apply hfield
    rw [CyclicLiftFiniteCyclotomicModelR16.lower_character]
    exact mem_characterField ρ.character l
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  have hUW : ∀ x ∈ C.radical b J,
      action F.phi (lift F.phi (C.representative u)) x ∈ C.radical (movedBase C u b) J := by
    intro x hx
    rw [← original_radical_map C hBN hroot F J u hu]
    exact ⟨x, hx, rfl⟩
  have hr := @CyclicLiftCharacterReturnR15.exists_corrected_return
    K G (Fin d) (Fin d → K) _ _ _ _ _ _ _ _ _
      (FiniteDimensional.finiteDimensional_pi (ι := Fin d) K)
    F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn) (ΞK) (ρK) (hK)
    (LinearEquiv.refl K (Fin d → K)) (K).subtype hAbs γ hfix
    (C.parabolic b J) (C.radical b J)
    le_sup_left le_sup_right h.disjoint h.product h.normal
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h'.disjoint h'.product h'.normal
    (original_parabolic_map C hBN hroot F J u hu) hUW
    r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
  obtain ⟨ν, A, AC, hXi, hval, hright, hD⟩ := hr
  refine ⟨ν, A, AC, hXi, hval, hright, ?_⟩
  intro z f
  exact hD (z ^ C.coxeter.length u) f

end Feit.CarterFiniteModelCorrectedReturnR16
