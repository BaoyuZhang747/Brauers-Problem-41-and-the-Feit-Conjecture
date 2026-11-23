import Feit.CoverThreeG23SameFaithfulR68
import Feit.CoverThreeG23OriginalBorelPeriodR69
import Feit.UniversalCentralQuotient

/-! The prescribed faithful character of the actual triple cover.

The Borel product, ordinary induced character, degree and period values are
constructed by the accepted original applications. No hBorel, complement,
matching character or matched-pair outcome is an input. The named standard
SL13 cover is bound to the SAME quotient coordinate by hC13; that model
equality is retained explicitly, although the cached section construction
uses only its universality and kernel order. Nonfaithful characters and the
actual simple-family classification remain separate original obligations. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.CoverThreeG23ConstructedFaithfulR69

open CoverThreeG23OriginalBorelSquareActionR69
open CoverThreeG23OriginalBorelInducedR69
open CoverThreeG23OriginalBorelPeriodR69

attribute [local instance] CoverThreeG23OriginalBorelSquareActionR69.prime13

/-- Eliminate the original Borel-input obligation for the SAME faithful rho.
All group maps and the literal inverse-image subgroup belong to the one
actual cover and PSL2(13) model. The table/Gauss/Brauer inputs are the precise
retained reference inputs, not the original conclusion. -/
theorem original_faithful
    {N A Q : Type} [Group N] [Finite N]
    [IsCyclic (Subgroup.center N)] [Group A] [Group Q]
    (C_N : UniversalPerfectCentralCover N A)
    (hAcenter : Subgroup.center A = ⊥)
    (hcardZ : Nat.card (Subgroup.center N) = 3)
    (hcardN : Nat.card N = 12737088)
    (j : Q →* A) (hj : Function.Injective j)
    (eQ : Q ≃* PSL13)
    (C13 : UniversalPerfectCentralCover SL13 Q)
    (hC13 : C13.projection = coordinateMap eQ)
    (hcardC13 : Nat.card C13.projection.ker = 2)
    (rho : OrdinaryIrreducibleCharacter N)
    (hfaithful : Function.Injective rho.representation)
    (hinvert : ∀ a : MulAut N, a ∉ innerAutomorphisms N →
      ∀ z : Subgroup.center N, a (z : N) = (z : N)⁻¹)
    (htableNon189 : rho.degree ≠ 189 → rho.field = cyclotomicField 3)
    (htable189 : rho.degree = 189 → rho.field = cyclotomicField 3 ⊔
      IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)})
    (hGauss13 : (1 / 2 : ℂ) *
      (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) =
        ((Real.sqrt 13 : ℂ) - 1) / 2)
    (hN : BrauerRealisationInput N)
    (hZ : BrauerRealisationInput (Subgroup.center N))
    (hH : BrauerRealisationInput (((borel eQ).map j).comap C_N.projection)) :
    ∃ P : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer,
      P.ambient = N ∧
      ((rho.degree = 189 ∧ P.pair.alpha.degree = 6 ∧
          P.pair.alpha.field = cyclotomicField 3 ⊔
            IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}) ∨
        (rho.degree ≠ 189 ∧ HEq P.lower (Subgroup.center N) ∧
          P.pair.alpha.degree = 1 ∧ P.pair.alpha.field = cyclotomicField 3)) := by
  classical
  let H : Subgroup N := ((borel eQ).map j).comap C_N.projection
  have hker : C_N.projection.ker = Subgroup.center N :=
    (C_N.center_eq_projection_kernel hAcenter).symm
  obtain ⟨s, hZH, hD, e, hs, hsi, he, hbe, hemul⟩ :=
    CoverThreeG23OriginalBorelProductR69.original_borel_product
      C_N.projection C_N.surjective hker hcardZ j hj C13 hcardC13 (borel eQ)
  have hmu : (mu eQ).character 1 = (6 : ℂ) := by
    rw [OrdinaryIrreducibleCharacter.character_one, mu_degree]
    norm_num
  exact CoverThreeG23SameFaithfulR68.original_faithful
    rho hfaithful hcardZ hcardN hinvert htableNon189 htable189 (borel_card eQ)
    (fun _ => ⟨H, hZH, e, mu eQ, period13, he, hmu,
      period13_gauss hGauss13, mu_values eQ,
      ⟨unipotent eQ (Multiplicative.ofAdd 1), mu_period_attained eQ⟩, hH⟩)
    hN hZ

end Feit.CoverThreeG23ConstructedFaithfulR69

