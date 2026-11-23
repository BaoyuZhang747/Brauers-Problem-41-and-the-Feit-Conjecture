import Feit.DoubleCoverQuotientCentralizerR37
import Feit.DoubleCoverOuterEvenR37
import Feit.DoubleCoverOriginalRealizationR37

/-! The original outer carrier on the printed finite overgroup. The same
centre quotient and outer involution derive the centralizer and full image;
the independent even-order element supplies the same lower line. The field
compositum is an internal arithmetic theorem, not a published matching input. -/
noncomputable section
namespace Feit.DoubleCoverOuterOriginalR37
open FiniteCyclicCarrier

universe u
variable {N Q E : Type u} [Group N] [Group Q] [Group E]
  [Group.IsPerfect N] [Nontrivial N] [Finite E]

/-- Compose the literal original quotient, carrier and realization without
reselecting the upper representation or either matched-pair witness. -/
theorem original_outer
    (j : N →* E) (hj : Function.Injective j) [j.range.Normal]
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (hAutIndex : (innerAutomorphisms Q).index = 2)
    (gamma : MulAut N) (gammaQ : MulAut Q) (t : E)
    (hcov : ∀ x : N, j (gamma x) = t * j x * t⁻¹)
    (hquot : ∀ x : N, pi (gamma x) = gammaQ (pi x))
    (houter : gammaQ ∉ (MulAut.conj : Q →* MulAut Q).range)
    (hindex : Nat.card (E ⧸ j.range) = 2)
    (Z : Subgroup E) [Z.Normal] (hZ : Z = (Subgroup.center N).map j)
    (rho : OrdinaryIrreducibleCharacter N) (hrat : rho.field = ⊥)
    (hfixed : ∀ x : N, rho.character (gamma x) = rho.character x)
    (X : CharacterExtensions j.range
      (Irr.ofOrdinary (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm)))
    {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
    (hR : ∀ e : E, (R.character e : ℂ) = X e)
    (n : ℕ) (hn : 0 < n) (h : E) (hh : orderOf h = 2 * n)
    (hqZ : orderOf (QuotientGroup.mk' Z h) = 2 * n) (hout : h ∉ j.range)
    (c : ℂˣ) (hc : IsPrimitiveRoot (c : ℂ) (2 * n))
    (hcompositum : cyclotomicField n ⊔ X.val.field = cyclotomicField (2 * n))
    (hBrauer : BrauerRealisationInput E) :
    Subgroup.centralizer (j.range : Set E) = Z ∧
    ∃ (hZT : Subgroup.centralizer (j.range : Set E) ≤ j.range)
      (hq : orderOf (QuotientGroup.mk' (Subgroup.centralizer (j.range : Set E)) h) = 2 * n),
      let Y := FiniteCyclicMatching.carrierLine j.range hZT
        (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm) X R hR h c
        (DoubleCoverOuterEvenR37.power_compatible j.range n hZT
          (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm) h hh hq c hc)
      ∃ P : CyclotomicMatchedPairData j.range
          (carrier (Subgroup.centralizer (j.range : Set E)) h)
          (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm) (conjugationImage j.range),
        P.alpha = alpha j.range (Subgroup.centralizer (j.range : Set E)) h Y ∧
        P.alpha.field = cyclotomicField n ∧
        P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation Y) ∧
        j.range ⊓ carrier Z h = carrier Z (h ^ 2) ∧
        ∃ D : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer,
          ∃ e : D.ambient ≃* E,
            (∀ x : D.normal, e (x : D.ambient) = j (D.normalEquiv x)) ∧
            D.lower.map e.toMonoidHom = carrier Z h ∧
            D.pair.alpha.field = P.alpha.field ∧
            D.pair.upperDimension = P.upperDimension ∧ HEq D.pair.upper P.upper ∧
            D.pair.lowerDimension = P.lowerDimension ∧ HEq D.pair.lower P.lower ∧
            HEq D.pair P ∧
            ∀ g : D.ambient, (D.pair.upper.character g : ℂ) =
              (P.upper.character (e g) : ℂ) := by
  have hcentral : Subgroup.centralizer (j.range : Set E) = Z :=
    (DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center
      j hj pi hpi gamma gammaQ t (fun x => (hcov x).symm) hquot houter hindex).trans hZ.symm
  have hZT : Subgroup.centralizer (j.range : Set E) ≤ j.range := by
    rw [hcentral, hZ]
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, rfl⟩
  have hq : orderOf (QuotientGroup.mk' (Subgroup.centralizer (j.range : Set E)) h) =
      2 * n := by
    exact ((QuotientGroup.quotientMulEquivOfEq hcentral).orderOf_eq
      (QuotientGroup.mk' (Subgroup.centralizer (j.range : Set E)) h)).symm.trans hqZ
  have hratT : (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm).field = ⊥ :=
    (OrdinaryIrreducibleCharacter.pullback_field rho
      (MonoidHom.ofInjective hj).symm.toMonoidHom
      (MonoidHom.ofInjective hj).symm.surjective).trans hrat
  have hnoncomm : ¬ IsMulCommutative j.range := by
    letI : Group.IsPerfect j.range := Group.IsPerfect.range j
    letI : Nontrivial j.range := (MonoidHom.ofInjective hj).symm.toEquiv.nontrivial
    exact Group.IsPerfect.not_isMulCommutative j.range
  have hdesc : CenterQuotientAutomorphisms.automorphismHom pi hpi hker gamma = gammaQ := by
    apply MulEquiv.ext
    intro q
    obtain ⟨x, rfl⟩ := hpi q
    exact (CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker gamma x).trans
      (hquot x)
  have houter' : CenterQuotientAutomorphisms.automorphismHom pi hpi hker gamma ∉
      innerAutomorphisms Q := by
    simpa only [hdesc] using houter
  obtain ⟨P, hAlpha, hfield, hupperDim, hupper, hlowerDim, hlower, hmeet⟩ :=
    DoubleCoverOuterEvenR37.original_outer_even j.range n hZT hn
      (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm) hratT hnoncomm X R hR
      h hh hq hindex hout c hc hcompositum hBrauer
  obtain ⟨D, e, hnormal, hlowerMap, hDfield, hDupperDim, hDupper,
      hDlowerDim, hDlower, hpair, hchar⟩ :=
    DoubleCoverOriginalRealizationR37.original_realization
      j hj pi hpi hker hAutIndex gamma houter' t hcov rho hfixed
      (carrier (Subgroup.centralizer (j.range : Set E)) h) P
  refine ⟨hcentral, hZT, hq, P, hAlpha, hfield, hupperDim, hupper,
    hlowerDim, hlower, ?_, D, e, hnormal, ?_, hDfield, hDupperDim,
    hDupper, hDlowerDim, hDlower, hpair, hchar⟩
  · simpa only [hcentral] using hmeet
  · simpa only [hcentral] using hlowerMap

end Feit.DoubleCoverOuterOriginalR37
