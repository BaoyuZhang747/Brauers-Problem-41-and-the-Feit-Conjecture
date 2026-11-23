import Feit.E6ZeroOrbitSameLineR57
import Feit.E6ZeroSplitTwistedMatchedR55

/-! Original length-three split/twisted lower construction. The retained
R38 callers construct one lower line with the actual power c or c*gamma.
The SAME descended upper supplies trace and irreducibility; actual three
labels supply the full actor. The diagonal subgroup is bottom in this
branch. The retained caller derives the line field and common return;
neither a separate Y nor its field/return outcomes are inputs here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitSplitTwistedR57
open AbelianTwoSemidirectGeometry CyclicNormCarrier
variable {Q S O P : Type} [Group Q] [Group S] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite S] [Finite O] [Finite P]
  (psi : O × P →* MulAut S)

theorem split_from_phase
    (D0 L : Subgroup (Ambient psi)) [D0.Normal] [IsMulCommutative L]
    (hLS : L ≤ (normalN psi))
    (gamma phi h : (Ambient psi)) (f : ℕ)
    (hD0 : (normalN psi) ⊔ Subgroup.zpowers gamma = D0)
    (hnoncomm : ¬ IsMulCommutative (normalN psi))
    (hgammaL : gamma ∈ Subgroup.centralizer (L : Set (Ambient psi)))
    (hhL : h ∈ Subgroup.centralizer (L : Set (Ambient psi)))
    (hhgamma : Commute h gamma) (hgamma2 : gamma ^ 2 = 1)
    (hperiodGamma : period (normalN psi) gamma = 2) (hperiodH : period D0 h = f)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D0 h) = ⊤)
    (c : L) (hpower : h ^ f = (c : (Ambient psi)))
    {F Gamma : Type} [Group F] [Group Gamma]
    (e : (Ambient psi) ⧸ (normalN psi) ≃* F × Gamma) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' (normalN psi) gamma) = (1,g))
    (hg : Subgroup.zpowers g = ⊤)
    (hh : QuotientGroup.mk' (normalN psi) h = QuotientGroup.mk' (normalN psi) phi)
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = lambda c)
    (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho))
    (hrho : rho.field ≤ K) (hXE : upper.val.field ≤ E)
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (j : Ambient psi →* MulAut S) (hj : Function.Injective j)
    (hconj : ∀ b s, SemidirectProduct.inl (j b s) =
      b * SemidirectProduct.inl s * b⁻¹)
    (delta : MulAut S) (labels : Fin 3 → Irr S)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ s, rho ((delta ^ (k : ℕ)) s) = labels k s)
    (hform : ∀ a : MulAut S, ∃ b : Ambient psi, ∃ k : Fin 3,
      a = j b * delta ^ (k : ℕ))
    (lift : Ambient psi →* MulAut Q)
    (hlift : ∀ b q, pi (lift b q) = j b (pi q))
    (hA : BrauerRealisationInput (Ambient psi))
    (hSub : ∀ H : Subgroup (Ambient psi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho) upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho) hA tau
      (QuotientGroup.mk' (normalN psi) phi) = CyclotomicKummerCocycle.complexRatio zeta tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho) upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho) hA tau
      (QuotientGroup.mk' (normalN psi) gamma) = 1) :
    ∃ P : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let i : S →* Ambient psi := SemidirectProduct.inl
  have hv := E6ZeroOrbitSameLineR57.upper_normal_values psi rho upper
  have hi := E6ZeroOrbitFullActorR57.inner_action i SemidirectProduct.inl_injective j hconj
  have hrange := E6ZeroOrbitFullActorR57.full_stabilizer_range i j hconj rho
    upper.val hv delta labels hlabels hzero htransport hform
  have hSi : i.range = normalN psi := (normalN_eq_range psi).symm
  have htheta : (bottomCharacter psi rho).field ≤ K := by
    simpa only [bottomCharacter_field] using hrho
  have hinflate' : ∀ q, chiQ.character q = rho.realization.character (pi q) := by
    simpa only [Irr.realization_character] using hinflate
  have hv' : ∀ s, upper.val (i s) = rho.realization.character s := by
    simpa only [Irr.realization_character] using hv
  have hc : ∀ l : L, ∀ d : (⊥ : Subgroup (Ambient psi)),
      Commute (l : Ambient psi) (d : Ambient psi) := by
    intro l d
    have hd : (d : Ambient psi) = 1 := d.property
    rw [hd]
    exact Commute.one_right _
  have hnorm (a : Ambient psi) : a ∈ Subgroup.normalizer
      ((⊥ : Subgroup (Ambient psi)) : Set (Ambient psi)) := by
    rw [Subgroup.normalizer_eq_top]
    trivial
  exact E6ZeroSplitTwistedMatchedR55.split_from_phase
    (normalN psi) (normalN psi) D0 L ⊥ le_rfl hLS bot_le (sup_bot_eq _)
    gamma phi h f hD0 hc (inf_bot_eq _) hnoncomm hgammaL (hnorm gamma)
    hhL (hnorm h) hhgamma hgamma2 hperiodGamma hperiodH hgen c hpower
    e g hgamma hg hh lambda K E hKE hE hLambda zeta htE halpha
    pi hpi hker chiQ rho.realization hinflate' j hj hrange lift hlift i hi hSi
    (bottomCharacter psi rho) upper htheta hXE
    (E6ZeroOrbitSameLineR57.upper_normal_irreducible psi rho upper) hv'
    hA hSub hBB hBU tau hrelativeGen hphase hgraph

theorem twisted_from_phase
    (L : Subgroup (Ambient psi)) [IsMulCommutative L] (hLS : L ≤ (normalN psi))
    (hnoncomm : ¬ IsMulCommutative (normalN psi))
    (phi h gamma : (Ambient psi)) (f : ℕ) (c : L)
    (hhL : h ∈ Subgroup.centralizer (L : Set (Ambient psi)))
    (hgamma : gamma ^ 2 = 1) (hcGamma : Commute (c : (Ambient psi)) gamma)
    (hperiod : period (normalN psi) h = 2 * f) (hpower : h ^ f = (c : (Ambient psi)) * gamma)
    (hh : QuotientGroup.mk' (normalN psi) h = QuotientGroup.mk' (normalN psi) phi)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' (normalN psi) phi) = ⊤)
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = lambda c)
    (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho))
    (hrho : rho.field ≤ K) (hXE : upper.val.field ≤ E)
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (j : Ambient psi →* MulAut S) (hj : Function.Injective j)
    (hconj : ∀ b s, SemidirectProduct.inl (j b s) =
      b * SemidirectProduct.inl s * b⁻¹)
    (delta : MulAut S) (labels : Fin 3 → Irr S)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ s, rho ((delta ^ (k : ℕ)) s) = labels k s)
    (hform : ∀ a : MulAut S, ∃ b : Ambient psi, ∃ k : Fin 3,
      a = j b * delta ^ (k : ℕ))
    (lift : Ambient psi →* MulAut Q)
    (hlift : ∀ b q, pi (lift b q) = j b (pi q))
    (hA : BrauerRealisationInput (Ambient psi))
    (hSub : ∀ H : Subgroup (Ambient psi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho) upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho) hA tau
      (QuotientGroup.mk' (normalN psi) phi) = CyclotomicKummerCocycle.complexRatio zeta tau.val) :
    ∃ Y : carrier (L ⊔ (⊥ : Subgroup (Ambient psi))) h →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ (⊥ : Subgroup (Ambient psi)) from le_sup_left).trans
        (le_carrier (L ⊔ (⊥ : Subgroup (Ambient psi))) h)) l) = lambda l) ∧
      Y (generator (L ⊔ (⊥ : Subgroup (Ambient psi))) h) = Units.map cyclotomicClosure.subtype.toMonoidHom zeta ∧
      ∃ hGamma : gamma ∈ carrier (L ⊔ (⊥ : Subgroup (Ambient psi))) h,
        Y ⟨gamma, hGamma⟩ = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
        P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let i : S →* Ambient psi := SemidirectProduct.inl
  have hv := E6ZeroOrbitSameLineR57.upper_normal_values psi rho upper
  have hi := E6ZeroOrbitFullActorR57.inner_action i SemidirectProduct.inl_injective j hconj
  have hrange := E6ZeroOrbitFullActorR57.full_stabilizer_range i j hconj rho
    upper.val hv delta labels hlabels hzero htransport hform
  have hSi : i.range = normalN psi := (normalN_eq_range psi).symm
  have htheta : (bottomCharacter psi rho).field ≤ K := by
    simpa only [bottomCharacter_field] using hrho
  have hinflate' : ∀ q, chiQ.character q = rho.realization.character (pi q) := by
    simpa only [Irr.realization_character] using hinflate
  have hv' : ∀ s, upper.val (i s) = rho.realization.character s := by
    simpa only [Irr.realization_character] using hv
  have hc : ∀ l : L, ∀ d : (⊥ : Subgroup (Ambient psi)),
      Commute (l : Ambient psi) (d : Ambient psi) := by
    intro l d
    have hd : (d : Ambient psi) = 1 := d.property
    rw [hd]
    exact Commute.one_right _
  have hnorm (a : Ambient psi) : a ∈ Subgroup.normalizer
      ((⊥ : Subgroup (Ambient psi)) : Set (Ambient psi)) := by
    rw [Subgroup.normalizer_eq_top]
    trivial
  exact E6ZeroSplitTwistedMatchedR55.twisted_from_phase
    (normalN psi) (normalN psi) L ⊥ le_rfl hLS bot_le (sup_bot_eq _)
    hc (inf_bot_eq _) hnoncomm phi h gamma f c hhL (hnorm h)
    hgamma hcGamma hperiod hpower hh hgen lambda K E hKE hE hLambda zeta htE halpha
    pi hpi hker chiQ rho.realization hinflate' j hj hrange lift hlift i hi hSi
    (bottomCharacter psi rho) upper htheta hXE
    (E6ZeroOrbitSameLineR57.upper_normal_irreducible psi rho upper) hv'
    hA hSub hBB hBU tau hrelativeGen hphase

end Feit.E6ZeroOrbitSplitTwistedR57
