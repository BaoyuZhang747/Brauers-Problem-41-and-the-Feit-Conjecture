import Feit.E6ZeroFixedSplitTwistedR55
import Feit.E6ZeroOuterCoordinatePeriodsR55

/-! Exact actual-coordinate application to the fixed split/twisted caller.
The SAME ambient, prescribed chi, rho, alpha, upper X, literal Lang lift and
root phase are retained. Quotient period/generation and split graph cover
are derived from the pinned outer coordinates. Nontrivial c powers upstairs,
actual geometry and trace population remain original internal obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroFixedCoordinateMatchedR55
open CyclicNormCarrier AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55
open E6ZeroOuterCoordinatePeriodsR55
variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (phi : O × P →* MulAut D)

abbrev sameLift (gD : D) (q0 : O × P) : Ambient phi := ⟨gD,q0⟩
abbrev pureActor (q0 : O × P) : Ambient phi := SemidirectProduct.inr q0

theorem split_from_coordinates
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
    (f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (gamma0 q0 : O × P)
    (hgamma0 : coords gamma0 = (1, Multiplicative.ofAdd 1))
    (hq0 : coords q0 = (Multiplicative.ofAdd 1, 1)) (gD : D)
    (L Delta : Subgroup (Ambient phi))
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ (embedded phi S)) (hDD : Delta ≤ (normalN phi))
    (hSDDelta : (embedded phi S) ⊔ Delta = (normalN phi))
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : (Ambient phi)) (d : (Ambient phi)))
    (hdisjoint : L ⊓ Delta = ⊥) (hnoncomm : ¬ IsMulCommutative (embedded phi S))
    (hgammaL : (pureActor phi gamma0) ∈ Subgroup.centralizer (L : Set (Ambient phi)))
    (hgammaDelta : (pureActor phi gamma0) ∈ Subgroup.normalizer (Delta : Set (Ambient phi)))
    (hhL : (sameLift phi gD q0) ∈ Subgroup.centralizer (L : Set (Ambient phi)))
    (hhDelta : (sameLift phi gD q0) ∈ Subgroup.normalizer (Delta : Set (Ambient phi)))
    (hhgamma : Commute (sameLift phi gD q0) (pureActor phi gamma0))
    (c : L) (hpower : (sameLift phi gD q0) ^ f = (c : (Ambient phi)))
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
      (QuotientGroup.mk' (normalN phi) (pureActor phi q0)) = CyclotomicKummerCocycle.complexRatio zeta tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val) (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) (pureActor phi gamma0)) = 1) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hq : (coords q0).1 = Multiplicative.ofAdd 1 := congrArg Prod.fst hq0
  obtain ⟨hperiodGamma,hgamma2,hperiodH⟩ :=
    split_periods phi f coords gamma0 q0 hgamma0 hq gD
  have hgen := split_generates phi f coords q0 hq gD
  let e := (outerQuotient phi).trans coords
  have hgamma : e (QuotientGroup.mk' (normalN phi) (pureActor phi gamma0)) =
      (1, Multiplicative.ofAdd 1) := hgamma0
  have hg : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨(x.toAdd.val : ℤ), ?_⟩
    change (Multiplicative.ofAdd (1 : ZMod 2)) ^ (x.toAdd.val : ℤ) = x
    rw [zpow_natCast, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
    rfl
  have hh := E6ZeroSameLiftPeriodsR55.same_right_quotient phi (normalN phi)
    SemidirectProduct.range_inl_eq_ker_rightHom.le gD q0
  exact E6ZeroFixedSplitTwistedR55.split_from_phase S phi pi hpi hker chi hcentral
    rho hrational alpha halpha X j hj hjsurj hconj lift hlift
    (graphCover phi f coords) L Delta hLS hDD hSDDelta
    (pureActor phi gamma0) (pureActor phi q0) (sameLift phi gD q0) f
    (split_graph_cover phi f coords gamma0 hgamma0)
    hc hdisjoint hnoncomm hgammaL hgammaDelta hhL hhDelta hhgamma hgamma2
    hperiodGamma hperiodH hgen c hpower e (Multiplicative.ofAdd 1) hgamma hg hh
    lambda K E hKE hE hLambda zeta htE hrootPower hXE hA hSub hBB hBU
    tau hrelativeGen hphase hgraph

theorem twisted_from_coordinates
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
    (f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod (2*f)))
    (q0 : O × P) (hq0 : coords q0 = Multiplicative.ofAdd 1) (gD : D)
    (gamma : Ambient phi) (c : L)
    (hhL : (sameLift phi gD q0) ∈ Subgroup.centralizer (L : Set (Ambient phi)))
    (hhDelta : (sameLift phi gD q0) ∈ Subgroup.normalizer (Delta : Set (Ambient phi)))
    (hgamma : gamma ^ 2 = 1) (hcGamma : Commute (c : (Ambient phi)) gamma)
    (hpower : (sameLift phi gD q0) ^ f = (c : (Ambient phi)) * gamma)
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
      (QuotientGroup.mk' (normalN phi) (pureActor phi q0)) = CyclotomicKummerCocycle.complexRatio zeta tau.val) :
    ∃ Y : carrier (L ⊔ Delta) (sameLift phi gD q0) →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ Delta from le_sup_left).trans
        (le_carrier (L ⊔ Delta) (sameLift phi gD q0))) l) = lambda l) ∧
      Y (generator (L ⊔ Delta) (sameLift phi gD q0)) = Units.map cyclotomicClosure.subtype.toMonoidHom zeta ∧
      ∃ hGamma : gamma ∈ carrier (L ⊔ Delta) (sameLift phi gD q0),
        Y ⟨gamma, hGamma⟩ = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
        P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hperiod := cyclic_period phi (2*f) coords q0 hq0 gD
  have hgen := cyclic_generates phi (2*f) coords q0 hq0 (1 : D)
  have hh := E6ZeroSameLiftPeriodsR55.same_right_quotient phi (normalN phi)
    SemidirectProduct.range_inl_eq_ker_rightHom.le gD q0
  exact E6ZeroFixedSplitTwistedR55.twisted_from_phase S phi pi hpi hker chi hcentral
    rho hrational alpha halpha X j hj hjsurj hconj lift hlift
    L Delta hLS hDD hSDDelta hc hdisjoint hnoncomm
    (pureActor phi q0) (sameLift phi gD q0) gamma f c
    hhL hhDelta hgamma hcGamma hperiod hpower hh hgen
    lambda K E hKE hE hLambda zeta htE hrootPower hXE hA hSub hBB hBU
    tau hrelativeGen hphase

end Feit.E6ZeroFixedCoordinateMatchedR55
