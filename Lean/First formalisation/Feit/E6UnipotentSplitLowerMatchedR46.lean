import Feit.E6OriginalCoverActorR38
import Feit.E6OriginalSplitLineR38
import Feit.E6OriginalLowerConclusionR38
import Feit.E6LowerReturnComparisonR38
import Feit.OddClassicalSpinMatchingR34

/-! Native composition of the original split E6 lower construction with
the SAME upper return. This is an intermediate join: the upper character
and its one quotient return are supplied by the retained HC/product
constructor in the original-source caller. No lower line, lower field,
properness or common return is assumed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentSplitLowerMatchedR46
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

/-- The two cyclic lower constructions share the original alpha and c.
This is an intermediate join; the raw split HC/product caller constructs X. -/
theorem from_same_upper
    (S D D0 L Delta : Subgroup A) [S.Normal] [D.Normal] [D0.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hSD : S ≤ D) (hLS : L ≤ S) (hDD : Delta ≤ D)
    (hSDDelta : S ⊔ Delta = D)
    (gamma phi h : A) (f : ℕ)
    (hD0 : D ⊔ Subgroup.zpowers gamma = D0)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : L ⊓ Delta = ⊥) (hnoncomm : ¬ IsMulCommutative S)
    (hgammaL : gamma ∈ Subgroup.centralizer (L : Set A))
    (hgammaDelta : gamma ∈ Subgroup.normalizer (Delta : Set A))
    (hhL : h ∈ Subgroup.centralizer (L : Set A))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set A))
    (hhgamma : Commute h gamma) (hgamma2 : gamma ^ 2 = 1)
    (hperiodGamma : period D gamma = 2) (hperiodH : period D0 h = f)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D0 h) = ⊤)
    (c : L) (hpower : h ^ f = (c : A))
    {F Gamma : Type u} [Group F] [Group Gamma]
    (e : A ⧸ D ≃* F × Gamma) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' D gamma) = (1,g))
    (hg : Subgroup.zpowers g = ⊤)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (lambda : L →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = lambda c)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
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
        ell (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio alpha sigma ∧
        ell (QuotientGroup.mk' D gamma) = 1) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let C := L ⊔ Delta
  let C0 := carrier C gamma
  let H := carrier C0 h
  have hCD : C ≤ D := sup_le (hLS.trans hSD) hDD
  have hDD0 : D ≤ D0 := by rw [← hD0]; exact le_sup_left
  have hgD0 : gamma ∈ D0 := by
    rw [← hD0]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers gamma)
  obtain ⟨beta,hBetaL,hBetaDelta,hBetaField⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hc hdisjoint lambda
  obtain ⟨hgNorm,hgInv⟩ := E6OriginalBaseLineR38.invariant L Delta hc
    gamma hgammaL hgammaDelta lambda beta hBetaL hBetaDelta
  obtain ⟨hhNorm,hhInv⟩ := E6OriginalBaseLineR38.invariant L Delta hc
    h hhL hhDelta lambda beta hBetaL hBetaDelta
  let cC : C := Subgroup.inclusion le_sup_left c
  have hAlpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = beta cC := by
    rw [hBetaL]
    exact halpha
  obtain ⟨hinter,beta0,hBeta0,hBetaGamma,Y,hY0,hYh⟩ :=
    E6OriginalSplitLineR38.split_line D D0 C hDD0 hCD gamma h f hgD0
      hgNorm hhNorm hhgamma hperiodGamma hgamma2 hperiodH cC hpower
      beta 1 (Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
      (by simp) hAlpha hgInv hhInv
  have hCH : C ≤ H := (le_carrier C gamma).trans (le_carrier C0 h)
  have hDH : D ⊔ H = ⊤ := by
    have hz : Subgroup.zpowers gamma ≤ H :=
      (show Subgroup.zpowers gamma ≤ C0 from le_sup_right).trans (le_carrier C0 h)
    calc
      D ⊔ H = (D ⊔ Subgroup.zpowers gamma) ⊔ H := by
        rw [sup_assoc, sup_eq_right.mpr hz]
      _ = D0 ⊔ H := by rw [hD0]
      _ = ⊤ := ambient_cover D0 C0 h hgen
  have hcover : S ⊔ H = ⊤ := E6OriginalLowerConclusionR38.original_cover
    S Delta D H hSDDelta (le_sup_right.trans hCH) hDH
  have hMC : H ⊓ S ≤ C := by
    intro x hx
    exact hinter.le ⟨hx.1,hSD hx.2⟩
  have hproper : H ⊓ S < S :=
    E6OriginalLowerConclusionR38.lower_proper H S L Delta hc hMC hnoncomm
  have hYB (c : C) : Y (Subgroup.inclusion hCH c) = beta c :=
    (hY0 (Subgroup.inclusion (le_carrier C gamma) c)).trans (hBeta0 c)
  have hfield : characterField (fun x : (H ⊓ S : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = K :=
    (E6OriginalLowerConclusionR38.lower_field H S C L hCH le_sup_left hLS hMC
      lambda beta Y hYB hBetaL hBetaField).trans hLambda
  have hBetaK : characterField (fun c => (beta c : ℂ)) ≤ K :=
    (hBetaField.trans hLambda).le
  have hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ D →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ell.comp (QuotientGroup.mk' D)) ∧
        LinearCharacterGalois.coefficient sigma Y =
          (ell.comp ((QuotientGroup.mk' D).comp H.subtype)) * Y := by
    intro sigma hfix
    obtain ⟨ell,hXell,hell,hgammaell⟩ := hUpper sigma hfix
    exact ⟨ell,hXell,E6LowerReturnComparisonR38.split_lower_return D C hCD
      e gamma phi h g hgamma hg hh beta beta0 hBeta0 hBetaGamma alpha Y hY0 hYh
      K hBetaK sigma hfix ell hell hgammaell⟩
  exact attach_linear S D H hSD pi hpi hker chiN chiQ hinflate j hj hrange
    lift hlift i hi hSi X hX hXQ Y hcover hproper K hfield
    hA (hSub H) hBB hBU hReturn

end Feit.E6UnipotentSplitLowerMatchedR46
