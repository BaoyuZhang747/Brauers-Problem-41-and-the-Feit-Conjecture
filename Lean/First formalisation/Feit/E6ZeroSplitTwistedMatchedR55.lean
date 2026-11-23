import Feit.E6ZeroSameLineMatchedR55
import Feit.E6ZeroLineReturnInputsR55
import Feit.E6OriginalSplitLineR38
import Feit.E6OriginalTwistedLineR38

/-! Original ZERO split/twisted callers from the actual single-generator
phase. Each branch constructs ONE beta and ONE Y with R38, derives the
field/one-return inputs of that same Y, and invokes the new canonical
all-coefficient/full-cover assembly. No lower line or all-coefficient
upper-return conclusion is supplied. The actual upper X, phase, carrier
geometry and original cover/full actor are internal upstream data. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSplitTwistedMatchedR55
open CyclicNormCarrier
universe u
variable {A N Q : Type u} [Group A] [Finite A] [Group N] [Finite N]
  [Group.IsPerfect N] [Group Q]

theorem split_from_phase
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
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ) (htE : (alpha : ℂ) ∈ E)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = lambda c)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (theta : Irr D) (X : CharacterExtensions D theta)
    (htheta : theta.field ≤ K) (hXE : X.val.field ≤ E)
    (hX : Representation.IsIrreducible
      (X.val.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (hA : BrauerRealisationInput A)
    (hSub : ∀ H : Subgroup A, BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio alpha tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D gamma) = 1) :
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
  have hYB (c : C) : Y (Subgroup.inclusion hCH c) = beta c :=
    (hY0 (Subgroup.inclusion (le_carrier C gamma) c)).trans (hBeta0 c)
  have hBetaK : characterField (fun c => (beta c : ℂ)) ≤ K :=
    (hBetaField.trans hLambda).le
  obtain ⟨hYE, hfirst⟩ := E6ZeroLineReturnInputsR55.split_line_inputs
    D theta X K E hKE hE htheta hA C hCD e gamma phi h g hgamma hg hh
    beta beta0 hBeta0 hBetaGamma alpha Y hY0 hYh hBetaK htE tau hphase hgraph
  exact E6ZeroSameLineMatchedR55.from_same_line S D H L Delta hSD hLS hc hCH hinter
    hSDDelta hDH hnoncomm lambda beta Y hYB hBetaL hBetaField theta X K E
    hKE hE htheta hLambda hXE hYE hA (hSub H) tau hrelativeGen hfirst
    pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi hSi hX hXQ hBB hBU

theorem twisted_from_phase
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
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ) (htE : (alpha : ℂ) ∈ E)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = lambda c)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (theta : Irr D) (X : CharacterExtensions D theta)
    (htheta : theta.field ≤ K) (hXE : X.val.field ≤ E)
    (hX : Representation.IsIrreducible
      (X.val.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (hA : BrauerRealisationInput A)
    (hSub : ∀ H : Subgroup A, BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio alpha tau.val) :
    ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ Delta from le_sup_left).trans
        (le_carrier (L ⊔ Delta) h)) l) = lambda l) ∧
      Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
      ∃ hGamma : gamma ∈ carrier (L ⊔ Delta) h,
        Y ⟨gamma, hGamma⟩ = 1 ∧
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
  have hAlphaF : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = beta cC := by
    rw [hBetaL]
    exact halpha
  have hAlpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ (2 * f) =
      (beta cC) ^ 2 := by
    rw [Nat.mul_comm 2 f, pow_mul, hAlphaF]
  obtain ⟨hinter, hGammaH, Y, hYB, hYh, hYgamma⟩ :=
    E6OriginalTwistedLineR38.twisted_line D C hCD h gamma f cC hn hgamma
      hcGamma hperiod hpower beta _ hinv hAlpha
  have hBetaK : characterField (fun x => (beta x : ℂ)) ≤ K :=
    (hBetaField.trans hLambda).le
  have hYgammaOne : Y ⟨gamma, hGammaH⟩ = 1 := by
    rw [hYgamma, hAlphaF, div_self']
  have hDH : D ⊔ H = ⊤ := ambient_cover D C h (by rw [hh]; exact hgen)
  obtain ⟨hYE, hfirst⟩ := E6ZeroLineReturnInputsR55.twisted_line_inputs
    D theta X K E hKE hE htheta hA C hCD phi h hh beta alpha Y hYB hYh
    hBetaK htE tau hphase
  refine ⟨Y, ?_, hYh, hGammaH, hYgammaOne, ?_⟩
  · intro l
    exact (hYB (Subgroup.inclusion le_sup_left l)).trans (hBetaL l)
  · exact E6ZeroSameLineMatchedR55.from_same_line S D H L Delta hSD hLS hc
      (le_carrier C h) hinter hSDDelta hDH hnoncomm lambda beta Y hYB hBetaL hBetaField
      theta X K E hKE hE htheta hLambda hXE hYE hA (hSub H) tau hrelativeGen hfirst
      pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi hSi hX hXQ hBB hBU

end Feit.E6ZeroSplitTwistedMatchedR55
