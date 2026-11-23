import Feit.E6OriginalCoverActorR38
import Feit.E6OriginalTwistedLineR38
import Feit.E6OriginalLowerConclusionR38
import Feit.E6LowerReturnComparisonR38
import Feit.OddClassicalSpinMatchingR34

/-! Native composition of the original twisted E6 lower construction with
the SAME upper return. This is an intermediate join: the upper character
and its one quotient return are supplied by the retained HC/local-global
constructor in the original-source caller. No lower line, lower field,
properness or common return is assumed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentTwistedLowerMatchedR46
open CyclicNormCarrier G2OriginalOddMatchedPairR28
open CentralInflationTransportR34

universe u
variable {A N Q : Type u} [Group A] [Finite A] [Group N] [Finite N]
  [Group.IsPerfect N] [Group Q]

private theorem attach_linear
    (S D H : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (X : Irr A) (hX : Representation.IsIrreducible
      (X.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (Y : H →* ℂˣ) (hSup : S ⊔ H = ⊤) (hProper : H ⊓ S < S)
    (K : IntermediateField ℚ ℂ)
    (hField : characterField (fun x : (H ⊓ S : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = K)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ D →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ell.comp (QuotientGroup.mk' D)) ∧
        LinearCharacterGalois.coefficient sigma Y =
          (ell.comp ((QuotientGroup.mk' D).comp H.subtype)) * Y) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hY := OddClassicalSpinMatchingR34.linear_restriction_irreducible S H Y
  have hf : (originalLower S H (linearIrr Y) hY).field = K := by
    let e : (S ⊓ H : Subgroup A) ≃* (H ⊓ S : Subgroup A) :=
      MulEquiv.subgroupCongr (inf_comm S H)
    have hv : (originalLower S H (linearIrr Y) hY).character =
        (fun x : (H ⊓ S : Subgroup A) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) ∘ e := by
      funext x
      change (linearIrr Y).realization.character ⟨x, x.property.2⟩ = _
      rw [Irr.realization_character, linearIrr_value]
      rfl
    change characterField _ = _
    rw [hv, characterField_comp_eq_of_surjective _ _ e.surjective]
    exact hField
  let q : A ⧸ S →* A ⧸ D := QuotientGroup.map S D (MonoidHom.id A) hSD
  have hr : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ell.comp (QuotientGroup.mk' S)) ∧
        Irr.galoisConjugate hH sigma (linearIrr Y) =
          (linearIrr Y).twist (ell.comp ((QuotientGroup.mk' S).comp H.subtype)) := by
    intro sigma hfix
    obtain ⟨ell, hx, hy⟩ := hReturn sigma hfix
    have hq : (ell.comp q).comp (QuotientGroup.mk' S) =
        ell.comp (QuotientGroup.mk' D) := by ext g; rfl
    have hqH : (ell.comp q).comp ((QuotientGroup.mk' S).comp H.subtype) =
        ell.comp ((QuotientGroup.mk' D).comp H.subtype) := by ext g; rfl
    refine ⟨ell.comp q, ?_, ?_⟩
    · simpa only [hq] using hx
    · rw [hqH]
      exact linear_galois_twist Y _ hH sigma hy
  obtain ⟨P, hPf, hPd⟩ := E6OriginalCoverActorR38.exists_original_realization
    pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi S H hSi
    X (linearIrr Y) hX hY hXQ hSup (by simpa only [inf_comm] using hProper)
    K hf hA hH hBB hBU hr
  refine ⟨P, hPf, hPd.trans ?_⟩
  exact Irr.degree_ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)

/-- Construct the actual lower line and its matched full-cover conclusion
from one already constructed upper character and its generator return.
The later original-source theorem must construct that upper character. -/
theorem from_same_upper
    (S D L Delta : Subgroup A) [S.Normal] [D.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hSD : S ≤ D) (hLS : L ≤ S) (hDD : Delta ≤ D)
    (hSDDelta : S ⊔ Delta = D)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : L ⊓ Delta = ⊥) (hnoncomm : ¬ IsMulCommutative S)
    (phi h gamma : A) (f : ℕ) (c : L)
    (hhL : h ∈ Subgroup.centralizer (L : Set A))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set A))
    (hgamma : gamma ^ 2 = 1) (hcGamma : Commute (c : A) gamma)
    (hperiod : period D h = 2 * f) (hpower : h ^ f = (c : A) * gamma)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D phi) = ⊤)
    (lambda : L →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ (2 * f) =
      (lambda c) ^ 2)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (X : Irr A) (hX : Representation.IsIrreducible
      (X.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (hA : BrauerRealisationInput A)
    (hSub : ∀ H : Subgroup A, BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (hUpper : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ D →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ell.comp (QuotientGroup.mk' D)) ∧
        ell (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio alpha sigma) :
    ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ Delta from le_sup_left).trans
        (le_carrier (L ⊔ Delta) h)) l) = lambda l) ∧
      Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
      ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let C := L ⊔ Delta
  let H := carrier C h
  have hCD : C ≤ D := sup_le (hLS.trans hSD) hDD
  obtain ⟨beta, hBetaL, hBetaDelta, hBetaField⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hc hdisjoint lambda
  obtain ⟨hn, hinv⟩ := E6OriginalBaseLineR38.invariant L Delta hc h hhL hhDelta
    lambda beta hBetaL hBetaDelta
  let cC : C := Subgroup.inclusion le_sup_left c
  have hAlpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ (2 * f) =
      (beta cC) ^ 2 := by rw [hBetaL]; exact halpha
  obtain ⟨hinter, hGammaH, Y, hYB, hYh, hYgamma⟩ :=
    E6OriginalTwistedLineR38.twisted_line D C hCD h gamma f cC hn hgamma
      hcGamma hperiod hpower beta _ hinv hAlpha
  have hMC : H ⊓ S ≤ C := by
    intro x hx
    exact hinter.le ⟨hx.1, hSD hx.2⟩
  have hproper : H ⊓ S < S :=
    E6OriginalLowerConclusionR38.lower_proper H S L Delta hc hMC hnoncomm
  have hcover : S ⊔ H = ⊤ := E6OriginalLowerConclusionR38.original_cover
    S Delta D H hSDDelta (le_sup_right.trans (le_carrier C h))
      (ambient_cover D C h (by rw [hh]; exact hgen))
  have hfield : characterField (fun x : (H ⊓ S : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = K :=
    (E6OriginalLowerConclusionR38.lower_field H S C L (le_carrier C h)
      le_sup_left hLS hMC lambda beta Y hYB hBetaL hBetaField).trans hLambda
  have hBetaK : characterField (fun x => (beta x : ℂ)) ≤ K :=
    (hBetaField.trans hLambda).le
  have hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ D →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ell.comp (QuotientGroup.mk' D)) ∧
        LinearCharacterGalois.coefficient sigma Y =
          (ell.comp ((QuotientGroup.mk' D).comp H.subtype)) * Y := by
    intro sigma hfix
    obtain ⟨ell, hXell, hell⟩ := hUpper sigma hfix
    exact ⟨ell, hXell, E6LowerReturnComparisonR38.twisted_lower_return D C hCD phi h hh
      beta alpha Y hYB hYh K hBetaK sigma hfix ell hell⟩
  refine ⟨Y, ?_, hYh, ?_⟩
  · intro l
    exact (hYB (Subgroup.inclusion le_sup_left l)).trans (hBetaL l)
  · exact attach_linear S D H hSD pi hpi hker chiN chiQ hinflate j hj hrange
      lift hlift i hi hSi X hX hXQ Y hcover hproper K hfield
      hA (hSub H) hBB hBU hReturn

end Feit.E6UnipotentTwistedLowerMatchedR46
