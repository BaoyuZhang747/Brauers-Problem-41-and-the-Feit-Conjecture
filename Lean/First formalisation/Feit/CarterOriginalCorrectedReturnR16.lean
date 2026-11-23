import Feit.CarterOriginalCorrectedActionR16
import Feit.CyclicLiftCharacterReturnR15

/-! Fixed original complex Levi traces construct the coefficient return of the
SAME Xi and its actual corrected operator. The quotient character is transported
through the literal eta inverse. No desired operator-return equation is an input.
This complex-automorphism statement does not extend an automorphism of a smaller
coefficient field to the complex numbers. -/
noncomputable section
namespace Feit.CarterOriginalCorrectedReturnR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterOriginalCorrectedPeriodR16
open CarterArbitraryMovingThetaR15 CarterTransportedBaseR15
open CarterOriginalCorrectedActionR16
open CyclicLiftGeometryR14 (lower lift)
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
  (γ : ℂ ≃+* ℂ) (hfix : ∀ l : C.levi J, γ (ρ.character l) = ρ.character l)

local notation "CP" => standardInducedSpace C (standardGeometry C hgeo) J hJ ρ
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu

include hirr hfix in
theorem exists_return (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ ν : carrier F.phi (C.levi J) (C.representative u) ⧸
        (lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u)) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ h x, A (Ξ h x) = (ν (QuotientGroup.mk'
          ((lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (C.representative u))) h) : ℂ) • Ξ h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise γ A f.val) ∧
        (∀ g f, AC (induced C hgeo J hJ ρ g f) = induced C hgeo J hJ ρ g (AC f)) ∧
        ∀ z : ℚ, ∀ f : CP,
          AC (corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z f) =
            (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
              r horder (F.fixes_representatives u)
              (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν
                (CyclicAutomorphismAmbient.generator F.phi) : ℂ) •
              corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z (AC f) := by
  letI : Representation.IsIrreducible ρ := hirr
  letI : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) ρ.asModule
  letI : Nontrivial (Fin d → ℂ) := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using
      (Module.finrank_pos : 0 < Module.finrank ℂ (Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : coordinate (LinearEquiv.refl ℂ (Fin d → ℂ)) ρ = ρ := by
    apply MonoidHom.ext
    intro l
    apply LinearMap.ext
    intro x
    rfl
  have hs : coordinateScalarExtension (RingHom.id ℂ) ρ = ρ := by
    apply MonoidHom.ext
    intro l
    change Matrix.toLin' (LinearMap.toMatrix' (ρ l)) = ρ l
    exact Matrix.toLin'_toMatrix' (ρ l)
  letI : Representation.IsIrreducible
      (coordinateScalarExtension (RingHom.id ℂ)
        (coordinate (LinearEquiv.refl ℂ (Fin d → ℂ)) ρ)) := by
    rw [he, hs]
    exact hirr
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
  have hr := CyclicLiftCharacterReturnR15.exists_corrected_return
    (phi := F.phi) (L := C.levi J) (n := C.representative u)
    (hL := F.levi_map J) («hn» := hn) (Ξ := Ξ) (ρ := ρ) (hext := hext)
    (e := LinearEquiv.refl ℂ (Fin d → ℂ)) (φ := RingHom.id ℂ) (γ := γ) (hfix := hfix)
    (P := C.parabolic b J) (U := C.radical b J)
    (hLP := le_sup_left) (hUP := le_sup_right) (hdis := h.disjoint) (hfactor := h.product)
    (Q := C.parabolic (movedBase C u b) J) (W := C.radical (movedBase C u b) J)
    (hLQ := le_sup_left) (hWQ := le_sup_right) (hdis' := h'.disjoint) (hfactor' := h'.product)
    (hPQ := original_parabolic_map C hBN hroot F J u hu) (hUW := hUW)
    r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
  obtain ⟨ν, A, AC, hXi, hval, hright, hD⟩ := hr
  refine ⟨ν, A, AC, hXi, hval, hright, ?_⟩
  intro z f
  exact hD (z ^ C.coxeter.length u) f

end Feit.CarterOriginalCorrectedReturnR16
