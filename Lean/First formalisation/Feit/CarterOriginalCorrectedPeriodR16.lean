import Feit.CarterSourceFieldCharacterR15
import Feit.CarterPositiveThetaPeriodR16
import Feit.CyclicLiftThetaPowerR14
import Feit.CarterOriginalSourceCancellationR15

/-! The corrected operator on the original coinduced carrier has the original
field-action period. Both moved parabolics and character invariance are derived
from the actual geometry and SAME chosen extension. The theta word is evaluated
by the actual positive-power theorem, then the literal representative power
cancels against the source extension. No normalized-period premise is used. -/
noncomputable section
namespace Feit.CarterOriginalCorrectedPeriodR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingParabolicR15 CarterTransportedBaseR15 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15 CarterRelativeActionR14
open CyclicLiftGeometryR14 (lift)
open CyclicLiftSourceTransportR14 (action action_lift lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J)

include hJ hu in
theorem target_subset : J ⊆ (movedBase C u b).support := by
  rw [← hu]
  exact imageSimple_subset C u b J hJ

include hBN hroot hu in
theorem original_parabolic_map :
    (C.parabolic b J).map (action F.phi (lift F.phi (C.representative u))).toMonoidHom =
      C.parabolic (movedBase C u b) J := by
  rw [action_lift]
  change (C.parabolic b J).map
    ((MulAut.conj (C.representative u)).toMonoidHom.comp F.phi.toMonoidHom) = _
  rw [← Subgroup.map_map, F.parabolic_map]
  change C.conjugate (C.representative u) (C.parabolic b J) = _
  rw [parabolic_conjugate C hBN hroot, hu]

include hBN hroot hu in
theorem original_radical_map :
    (C.radical b J).map (action F.phi (lift F.phi (C.representative u))).toMonoidHom =
      C.radical (movedBase C u b) J := by
  rw [action_lift]
  change (C.radical b J).map
    ((MulAut.conj (C.representative u)).toMonoidHom.comp F.phi.toMonoidHom) = _
  rw [← Subgroup.map_map, F.radical_map]
  change C.conjugate (C.representative u) (C.radical b J) = _
  rw [radical_conjugate C hBN hroot, hu]

variable {d : ℕ} (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (lowerHom F.phi (C.levi J) (C.representative u) l) = ρ l)

def corrected (z : ℚ) :
    Module.End ℂ (standardInducedSpace C (standardGeometry C hgeo) J hJ ρ) := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  exact CyclicLiftCorrectedCarrierR14.corrected
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product ρ F.phi (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu)
    Ξ hext (original_parabolic_map C hBN hroot F J u hu)
    (by
      intro x hx
      rw [← original_radical_map C hBN hroot F J u hu]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length u)

variable (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  (hirr : Representation.IsIrreducible ρ) (hcusp : Cuspidal C J ρ)
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C hgeo longest J ρ)
    (positiveRelativeGamma C hgeo longest J ρ))

include longest htwo hunramified hequal hproduct hcomm hG1 hG2 hirr hcusp hpositive in
theorem corrected_period (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z ^ r = 1 := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  have hn := CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu
  have hPQ := original_parabolic_map C hBN hroot F J u hu
  have hUW : ∀ x ∈ C.radical b J,
      action F.phi (lift F.phi (C.representative u)) x ∈
        C.radical (movedBase C u b) J := by
    intro x hx
    rw [← original_radical_map C hBN hroot F J u hu]
    exact ⟨x, hx, rfl⟩
  have hpow := CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl
  have hchar := CarterSourceFieldCharacterR15.field_moved_character
    C hBN hroot F J u hu ρ Ξ hext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change ((corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z ^ r) f).val x = f.val x
  have hp := CyclicLiftThetaPowerR14.corrected_source_period_theta
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product ρ F.phi (C.representative u)
    (F.levi_map J) hn Ξ hext hPQ hUW (z ^ C.coxeter.length u)
    (F.radical_map b J) r horder (F.fixes_representatives u) hpow f
  have ht := CarterPositiveThetaPeriodR16.theta_period C hBN hroot hgeo longest
    htwo hunramified hequal pin F hproduct hcomm hG1 hG2 J hJ u hu ρ hirr hcusp
    hchar hpositive r hweyl f z hz
  have hc := CarterOriginalSourceCancellationR15.source_power_cancel C pin F J
    h.disjoint h.product ρ u Ξ hext r horder hweyl f x
  rw [CyclicLiftSourceTransportR14.source_power F.phi (C.levi J)
    (C.representative u) Ξ ρ hext r horder (F.fixes_representatives u) hpow] at hc
  exact (congrFun hp x).trans
    ((congrArg (fun v => ρ ⟨C.representative u ^ r, hpow⟩ v) (congrFun ht x)).trans hc)

end Feit.CarterOriginalCorrectedPeriodR16
