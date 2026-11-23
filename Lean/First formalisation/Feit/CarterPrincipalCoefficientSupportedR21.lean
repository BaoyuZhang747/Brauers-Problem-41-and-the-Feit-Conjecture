import Feit.PrincipalLineCoefficientNormalizationR21
import Feit.PrincipalLineCoefficientAverageR21
import Feit.CarterOriginalSupportR16
import Feit.CarterStableWallOutsideParabolicR16

/-! Coefficient transport of arbitrary positive normalized operators on the
same original nontrivial pair-stabilizing Weyl support. The coefficient unit,
its target image, overlap, outside-parabolic condition and both support scalars
are derived; no chosen-average equality or matching operator is assumed. -/

noncomputable section
namespace Feit.CarterPrincipalCoefficientSupportedR21
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13 CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open PrincipalLineCoefficientTransportR21 PrincipalLineCoefficientAverageR21
open CarterCoefficientSupportSpaceR16

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (J : Finset I) (hJ : J ⊆ b.support) (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)

local notation "ρ₁" => linearCharacterRepresentation lam
local notation "ρ₂" => linearCharacterRepresentation (coefficientLine lam σ)
local notation "X₁" => inflated C hgeo J hJ ρ₁
local notation "X₂" => inflated C hgeo J hJ ρ₂
local notation "R₁" => coind (Subgroup.subtype (C.parabolic b J)) X₁
local notation "R₂" => coind (Subgroup.subtype (C.parabolic b J)) X₂
local notation "E" => PrincipalLineCoefficientTransportR21.coindEquiv
  (Subgroup.subtype (C.parabolic b J))
  (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)) lam σ

include hBN hproduct hroot pin in
theorem normalized_supported (w : D.W) (hp : pairStabilizes C J ρ₁ w) (hw : w ≠ 1)
    (A₁ : IntertwiningMap R₁ R₁) (A₂ : IntertwiningMap R₂ R₂)
    (hA₁ : A₁ ∈ supportSpace (C.parabolic b J) X₁ (C.representative w))
    (hA₂ : A₂ ∈ supportSpace (C.parabolic b J) X₂ (C.representative w))
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hquad₁ : A₁.toLinearMap * A₁.toLinearMap =
      ((q₁ : ℂ) - 1) • A₁.toLinearMap + (q₁ : ℂ) • 1)
    (hquad₂ : A₂.toLinearMap * A₂.toLinearMap =
      ((q₂ : ℂ) - 1) • A₂.toLinearMap + (q₂ : ℂ) • 1) :
    (∀ f : coindV (C.parabolic b J).subtype X₁, E (A₁ f) = A₂ (E f)) ∧ q₁ = q₂ := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let hstd : StandardLeviSplits C := ⟨hgeo.full b, hgeo.local_split b, hgeo.local_le b⟩
  letI : IsIrreducible ρ₁ := linearCharacterRepresentation_irreducible _
  letI : IsIrreducible ρ₂ := linearCharacterRepresentation_irreducible _
  let hn := representative_mem_normalizer C hBN hroot J ρ₁ w hp
  have hinter := CarterOriginalSupportR16.stable_overlap
    C hBN hproduct hroot hstd pin J hJ w hp.1
  have hout : C.representative w ∉ C.parabolic b J := by
    intro hmem
    exact hw (CarterStableWallOutsideParabolicR16.eq_one_of_stable_lift_mem
      C hBN hproduct hroot hstd pin J hJ w hp.1 hmem)
  obtain ⟨S₁, hS₁, _, _, _⟩ := CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
    C hBN hproduct hroot hstd pin J hJ ρ₁ w hp
      (orderOf w) (pow_orderOf_eq_one w)
  let S₂ := conjugateUnit σ S₁
  have hS₂ := conjugateUnit_covariance σ S₁ (C.levi J) lam (C.representative w) hn hS₁
  obtain ⟨c₁, hc₁⟩ := CarterCoefficientSupportLineR16.exists_scalar_of_support
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product ρ₁
    (C.representative w) hn S₁ hS₁ hinter A₁ hA₁
  obtain ⟨c₂, hc₂⟩ := CarterCoefficientSupportLineR16.exists_scalar_of_support
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product ρ₂
    (C.representative w) hn S₂ hS₂ hinter A₂ hA₂
  have h₁ := congrArg IntertwiningMap.toLinearMap hc₁
  have h₂ := congrArg IntertwiningMap.toLinearMap hc₂
  change A₁.toLinearMap = c₁ • (coefficientThetaMap
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product ρ₁
    (C.representative w) hn S₁.val hS₁).toLinearMap at h₁
  change A₂.toLinearMap = c₂ • (coefficientThetaMap
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product ρ₂
    (C.representative w) hn S₂.val hS₂).toLinearMap at h₂
  have h := PrincipalLineCoefficientNormalizationR21.normalized_transport
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product lam σ
    (C.representative w) hn S₁ S₂ hS₁ hS₂ c₁ c₂ hout hinter q₁ q₂ hq₁ hq₂
    (by
      have hq : A₁.toLinearMap ^ 2 =
          ((q₁ : ℂ) - 1) • A₁.toLinearMap + (q₁ : ℂ) • 1 :=
        (pow_two A₁.toLinearMap).trans hquad₁
      exact (congrArg (fun B : Module.End ℂ (coindV (C.parabolic b J).subtype X₁) =>
        B ^ 2) h₁).symm.trans (hq.trans
          (congrArg (fun B : Module.End ℂ (coindV (C.parabolic b J).subtype X₁) =>
            ((q₁ : ℂ) - 1) • B + (q₁ : ℂ) • 1) h₁)))
    (by
      have hq : A₂.toLinearMap ^ 2 =
          ((q₂ : ℂ) - 1) • A₂.toLinearMap + (q₂ : ℂ) • 1 :=
        (pow_two A₂.toLinearMap).trans hquad₂
      exact (congrArg (fun B : Module.End ℂ (coindV (C.parabolic b J).subtype X₂) =>
        B ^ 2) h₂).symm.trans (hq.trans
          (congrArg (fun B : Module.End ℂ (coindV (C.parabolic b J).subtype X₂) =>
            ((q₂ : ℂ) - 1) • B + (q₂ : ℂ) • 1) h₂)))
  constructor
  · intro f
    have hf := h.1 f
    rw [← h₁, ← h₂] at hf
    exact hf
  · exact h.2

end Feit.CarterPrincipalCoefficientSupportedR21
