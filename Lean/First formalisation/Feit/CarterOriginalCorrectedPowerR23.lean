import Feit.CyclicLiftPowerTerminalR23
import Feit.CarterOriginalCorrectedConclusionR16

/-! The SAME original Carter operator at an arbitrary Weyl-return exponent.
The existing positive theta-power theorem discharges the terminal evaluation;
the original lift factorization derives lower membership of the pure field
power. The condition u^m=1 is retained, without identifying original field
powers with a separate matrix model or assuming a shared scalar. -/
noncomputable section
namespace Feit.CarterOriginalCorrectedPowerR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterOriginalCorrectedPeriodR16 (target_subset original_parabolic_map original_radical_map)
open CyclicLiftSourceTransportR14 (action lowerHom)
open CyclicLiftGeometryR14 (lift)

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
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi

theorem pureField_pow_mem_lower (m : ℕ) (hweyl : u ^ m = 1) :
    (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut F.phi ^ m) :
      CyclicAutomorphismAmbient.Ambient F.phi) ∈
        CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u) :=
  CyclicLiftPowerTerminalR23.pureField_pow_mem F.phi (C.levi J)
    (C.representative u) (F.fixes_representatives u) m
    (CarterRepresentativeDefectR15.power_mem_levi C J u m hweyl)

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem corrected_pow_terminal (m : ℕ) (hweyl : u ^ m = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ))
    (f : standardInducedSpace C (standardGeometry C (hg)) J hJ rho) (x : G) :
    ((CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ^ m) f).val x =
        Xi (CyclicLiftPowerTerminalR23.purePower F.phi (C.levi J)
          (C.representative u) m
          (CarterRepresentativeDefectR15.power_mem_levi C J u m hweyl))
          (f.val ((F.phi ^ m).symm x)) := by
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  let h := (hg).full b J hJ
  let h' := (hg).full (CarterTransportedBaseR15.movedBase C u b) J
    (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (CarterTransportedBaseR15.movedBase C u b) J).subgroupOf
    (C.parabolic (CarterTransportedBaseR15.movedBase C u b) J)).Normal := h'.normal
  have hn := CarterSourceFieldCharacterR15.representative_normalizes
    C hstruct.2.2.2.2.1 (hroot hstruct) J u hu
  have hPQ := original_parabolic_map C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu
  have hUW : ∀ a ∈ C.radical b J,
      action F.phi (lift F.phi (C.representative u)) a ∈
        C.radical (CarterTransportedBaseR15.movedBase C u b) J := by
    intro a ha
    rw [← original_radical_map C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu]
    exact ⟨a, ha, rfl⟩
  have hchar := CarterSourceFieldCharacterR15.field_moved_character
    C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext
  have hTheta := CarterPositiveThetaPeriodR16.theta_period
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
    htwo' hunramified' hequal' pin F (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) J hJ u hu rho hirr hcusp hchar hpositive m hweyl
  exact CyclicLiftPowerTerminalR23.corrected_pow_terminal
    F.phi (C.levi J) (C.representative u)
    (C.parabolic b J) (C.radical b J)
    (C.parabolic (CarterTransportedBaseR15.movedBase C u b) J)
    (C.radical (CarterTransportedBaseR15.movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product rho
    (F.levi_map J) hn Xi hext hPQ hUW (z ^ C.coxeter.length u)
    (F.radical_map b J) (F.fixes_representatives u) m
    (CarterRepresentativeDefectR15.power_mem_levi C J u m hweyl)
    (fun f => hTheta f z hz) f x

end Feit.CarterOriginalCorrectedPowerR23
