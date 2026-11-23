import Feit.CarterOriginalSupportR16
import Feit.CarterCoefficientSupportLineR16

/-! The once-constructed original normalized coefficient spans its actual
double-coset support line. No coefficient, overlap or support-basis input. -/
noncomputable section
namespace Feit.CarterOriginalSupportLineR16

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterCoefficientIntertwinerR15
open CarterCoefficientSupportR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

variable {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [Representation.IsIrreducible ρ]
  (w : D.W) (hpair : pairStabilizes C J ρ w)

include hproduct pin in
theorem exists_normalized_support_line
    (m : ℕ) (hw : w ^ m = 1) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∃ S : (Module.End ℂ (Fin d → ℂ))ˣ,
      ∃ hS : ∀ (l : C.levi J) (v : Fin d → ℂ),
        (S : Module.End ℂ (Fin d → ℂ))
          (ρ (inverseLeviAction (C.levi J) (C.representative w)
            (representative_mem_normalizer C hBN hroot J ρ w hpair) l) v) =
          ρ l ((S : Module.End ℂ (Fin d → ℂ)) v),
      S ^ m = ρ.asGroupHom
        ⟨C.representative w ^ m, CarterRepresentativeDefectR15.power_mem_levi C J w m hw⟩ ∧
      coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair)
        (S : Module.End ℂ (Fin d → ℂ)) hS ≠ 0 ∧
      (∀ v : Fin d → ℂ,
        (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair)
          (S : Module.End ℂ (Fin d → ℂ)) hS
          (supportedUnit (C.parabolic b J)
            (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
              le_sup_left le_sup_right (hgeo.full J hJ).disjoint
              (hgeo.full J hJ).product ρ) v)).val (C.representative w) =
          ((Nat.card (C.radical b J) : ℂ)⁻¹ *
            ((overlap (C.parabolic b J) (C.radical b J) (C.representative w)).card : ℂ)) •
              (S : Module.End ℂ (Fin d → ℂ)) v) ∧
      ∀ A : Representation.IntertwiningMap
        (Representation.coind (C.parabolic b J).subtype
          (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
            le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ))
        (Representation.coind (C.parabolic b J).subtype
          (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
            le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)),
        (∀ v x, (¬ ∃ p : C.parabolic b J, ∃ q : C.parabolic b J,
          x = (p : G) * C.representative w * (q : G)) →
          (A (supportedUnit (C.parabolic b J)
            (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
              le_sup_left le_sup_right (hgeo.full J hJ).disjoint
              (hgeo.full J hJ).product ρ) v)).val x = 0) →
        ∃ c : ℂ, A = c • coefficientThetaMap (C.parabolic b J) (C.levi J)
          (C.radical b J) le_sup_left le_sup_right (hgeo.full J hJ).disjoint
          (hgeo.full J hJ).product ρ (C.representative w)
          (representative_mem_normalizer C hBN hroot J ρ w hpair)
          (S : Module.End ℂ (Fin d → ℂ)) hS := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨S, hS, hpow, hne, hval⟩ :=
    CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
      C hBN hproduct hroot hgeo pin J hJ ρ w hpair m hw
  refine ⟨S, hS, hpow, hne, hval, ?_⟩
  intro A hA
  exact CarterCoefficientSupportLineR16.exists_scalar_of_support
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair) S hS
    (CarterOriginalSupportR16.stable_overlap C hBN hproduct hroot hgeo pin J hJ w hpair.1)
    A hA

end Feit.CarterOriginalSupportLineR16
