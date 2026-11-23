import Feit.E6ZeroFixedSameLineR55
import Feit.E6ZeroSplitTwistedMatchedR55

/-! Original diagonal-fixed ZERO split/twisted callers. The prescribed cover
character and SAME rho/alpha/X determine the normal trace and full actor.
Each retained R38 branch constructs ONE beta and ONE Y, then derives that
Y's field and common-return prerequisite before the SAME-line attachment.
The lower root zeta is distinct from the fixed original middle alpha.
Generator phase, actual periods/powers and geometric applicability remain
internal original inputs. normalN(phi) is not middleL(phi). -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroFixedSplitTwistedR55
open CyclicNormCarrier AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55
variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (phi : O × P →* MulAut D)

theorem split_from_phase
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
    (hrational : rho.val.field = ⊥)
    (alpha : Irr (D ⋊[oddAction phi] O))
    (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹)
    (lift : Ambient phi →* MulAut Q)
    (hlift : ∀ a q, pi (lift a q) = j a (pi q))
    (D0 L Delta : Subgroup (Ambient phi)) [D0.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ (embedded phi S)) (hDD : Delta ≤ (normalN phi))
    (hSDDelta : (embedded phi S) ⊔ Delta = (normalN phi))
    (gamma fieldGen h : (Ambient phi)) (f : ℕ)
    (hD0 : (normalN phi) ⊔ Subgroup.zpowers gamma = D0)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : (Ambient phi)) (d : (Ambient phi)))
    (hdisjoint : L ⊓ Delta = ⊥) (hnoncomm : ¬ IsMulCommutative (embedded phi S))
    (hgammaL : gamma ∈ Subgroup.centralizer (L : Set (Ambient phi)))
    (hgammaDelta : gamma ∈ Subgroup.normalizer (Delta : Set (Ambient phi)))
    (hhL : h ∈ Subgroup.centralizer (L : Set (Ambient phi)))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set (Ambient phi)))
    (hhgamma : Commute h gamma) (hgamma2 : gamma ^ 2 = 1)
    (hperiodGamma : period (normalN phi) gamma = 2) (hperiodH : period D0 h = f)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D0 h) = ⊤)
    (c : L) (hpower : h ^ f = (c : (Ambient phi)))
    {F Gamma : Type} [Group F] [Group Gamma]
    (e : (Ambient phi) ⧸ (normalN phi) ≃* F × Gamma) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' (normalN phi) gamma) = (1,g))
    (hg : Subgroup.zpowers g = ⊤)
    (hh : QuotientGroup.mk' (normalN phi) h = QuotientGroup.mk' (normalN phi) fieldGen)
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (hrootPower : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = lambda c)
    (hXE : X.val.field ≤ E)
    (hA : BrauerRealisationInput (Ambient phi))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val) (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) fieldGen) = CyclotomicKummerCocycle.complexRatio zeta tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val) (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) gamma) = 1) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  letI : (embedded phi S).Normal := embedded_normal S phi j hconj
  have hSD : embedded phi S ≤ normalN phi := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp ha
    rfl
  let C := L ⊔ Delta
  let C0 := carrier C gamma
  let H := carrier C0 h
  have hCD : C ≤ (normalN phi) := sup_le (hLS.trans hSD) hDD
  have hDD0 : (normalN phi) ≤ D0 := by rw [← hD0]; exact le_sup_left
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
  have hAlpha : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = beta cC := by
    rw [hBetaL]
    exact hrootPower
  obtain ⟨hinter,beta0,hBeta0,hBetaGamma,Y,hY0,hYh⟩ :=
    E6OriginalSplitLineR38.split_line (normalN phi) D0 C hDD0 hCD gamma h f hgD0
      hgNorm hhNorm hhgamma hperiodGamma hgamma2 hperiodH cC hpower
      beta 1 (Units.map cyclotomicClosure.subtype.toMonoidHom zeta)
      (by simp) hAlpha hgInv hhInv
  have hCH : C ≤ H := (le_carrier C gamma).trans (le_carrier C0 h)
  have hDH : (normalN phi) ⊔ H = ⊤ := by
    have hz : Subgroup.zpowers gamma ≤ H :=
      (show Subgroup.zpowers gamma ≤ C0 from le_sup_right).trans (le_carrier C0 h)
    calc
      (normalN phi) ⊔ H = ((normalN phi) ⊔ Subgroup.zpowers gamma) ⊔ H := by
        rw [sup_assoc, sup_eq_right.mpr hz]
      _ = D0 ⊔ H := by rw [hD0]
      _ = ⊤ := ambient_cover D0 C0 h hgen
  have hYB (c : C) : Y (Subgroup.inclusion hCH c) = beta c :=
    (hY0 (Subgroup.inclusion (le_carrier C gamma) c)).trans (hBeta0 c)
  have hBetaK : characterField (fun c => (beta c : ℂ)) ≤ K :=
    (hBetaField.trans hLambda).le
  obtain ⟨hYE, hfirst⟩ := E6ZeroLineReturnInputsR55.split_line_inputs
    (normalN phi) (bottomCharacter phi rho.val) (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) K E hKE hE (rational_base_bound phi rho.val hrational K) hA C hCD e gamma fieldGen h g hgamma hg hh
    beta beta0 hBeta0 hBetaGamma zeta Y hY0 hYh hBetaK htE tau hphase hgraph
  exact E6ZeroFixedSameLineR55.from_same_line S phi pi hpi hker chi hcentral
    rho hrational alpha halpha X H L Delta hLS hc hCH hinter hSDDelta hDH
    hnoncomm lambda beta Y hYB hBetaL hBetaField K E hKE hE hLambda hXE hYE
    hA (hSub H) tau hrelativeGen hfirst j hj hjsurj hconj lift hlift hBB hBU

theorem twisted_from_phase
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
    (hrational : rho.val.field = ⊥)
    (alpha : Irr (D ⋊[oddAction phi] O))
    (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹)
    (lift : Ambient phi →* MulAut Q)
    (hlift : ∀ a q, pi (lift a q) = j a (pi q))
    (L Delta : Subgroup (Ambient phi))
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ (embedded phi S)) (hDD : Delta ≤ (normalN phi))
    (hSDDelta : (embedded phi S) ⊔ Delta = (normalN phi))
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : (Ambient phi)) (d : (Ambient phi)))
    (hdisjoint : L ⊓ Delta = ⊥) (hnoncomm : ¬ IsMulCommutative (embedded phi S))
    (fieldGen h gamma : (Ambient phi)) (f : ℕ) (c : L)
    (hhL : h ∈ Subgroup.centralizer (L : Set (Ambient phi)))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set (Ambient phi)))
    (hgamma : gamma ^ 2 = 1) (hcGamma : Commute (c : (Ambient phi)) gamma)
    (hperiod : period (normalN phi) h = 2 * f) (hpower : h ^ f = (c : (Ambient phi)) * gamma)
    (hh : QuotientGroup.mk' (normalN phi) h = QuotientGroup.mk' (normalN phi) fieldGen)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' (normalN phi) fieldGen) = ⊤)
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (hrootPower : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = lambda c)
    (hXE : X.val.field ≤ E)
    (hA : BrauerRealisationInput (Ambient phi))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val) (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) fieldGen) = CyclotomicKummerCocycle.complexRatio zeta tau.val) :
    ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ Delta from le_sup_left).trans
        (le_carrier (L ⊔ Delta) h)) l) = lambda l) ∧
      Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom zeta ∧
      ∃ hGamma : gamma ∈ carrier (L ⊔ Delta) h,
        Y ⟨gamma, hGamma⟩ = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
        P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  letI : (embedded phi S).Normal := embedded_normal S phi j hconj
  have hSD : embedded phi S ≤ normalN phi := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp ha
    rfl
  let C := L ⊔ Delta
  let H := carrier C h
  have hCD : C ≤ (normalN phi) := sup_le (hLS.trans hSD) hDD
  obtain ⟨beta, hBetaL, hBetaDelta, hBetaField⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hc hdisjoint lambda
  obtain ⟨hn, hinv⟩ := E6OriginalBaseLineR38.invariant L Delta hc h hhL hhDelta
    lambda beta hBetaL hBetaDelta
  let cC : C := Subgroup.inclusion le_sup_left c
  have hAlphaF : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = beta cC := by
    rw [hBetaL]
    exact hrootPower
  have hAlpha : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ (2 * f) =
      (beta cC) ^ 2 := by
    rw [Nat.mul_comm 2 f, pow_mul, hAlphaF]
  obtain ⟨hinter, hGammaH, Y, hYB, hYh, hYgamma⟩ :=
    E6OriginalTwistedLineR38.twisted_line (normalN phi) C hCD h gamma f cC hn hgamma
      hcGamma hperiod hpower beta _ hinv hAlpha
  have hBetaK : characterField (fun x => (beta x : ℂ)) ≤ K :=
    (hBetaField.trans hLambda).le
  have hYgammaOne : Y ⟨gamma, hGammaH⟩ = 1 := by
    rw [hYgamma, hAlphaF, div_self']
  have hDH : (normalN phi) ⊔ H = ⊤ := ambient_cover (normalN phi) C h (by rw [hh]; exact hgen)
  obtain ⟨hYE, hfirst⟩ := E6ZeroLineReturnInputsR55.twisted_line_inputs
    (normalN phi) (bottomCharacter phi rho.val) (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) K E hKE hE (rational_base_bound phi rho.val hrational K) hA C hCD fieldGen h hh beta zeta Y hYB hYh
    hBetaK htE tau hphase
  refine ⟨Y, ?_, hYh, hGammaH, hYgammaOne, ?_⟩
  · intro l
    exact (hYB (Subgroup.inclusion le_sup_left l)).trans (hBetaL l)
  · exact E6ZeroFixedSameLineR55.from_same_line S phi pi hpi hker chi hcentral
      rho hrational alpha halpha X H L Delta hLS hc (le_carrier C h) hinter hSDDelta hDH
      hnoncomm lambda beta Y hYB hBetaL hBetaField K E hKE hE hLambda hXE hYE
      hA (hSub H) tau hrelativeGen hfirst j hj hjsurj hconj lift hlift hBB hBU

end Feit.E6ZeroFixedSplitTwistedR55
