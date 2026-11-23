import Feit.E6ZeroOrbitSplitTwistedR57
import Feit.E6ZeroOuterCoordinatePeriodsR55

/-! Exact coordinates for the SAME length-three actor and nonpure Lang lift.
Only quotient periods/generation and the split graph kernel are derived
from the original outer coordinates. The nontrivial c or c*gamma upstairs,
selected rho/upper/lambda/root and original cover/orbit data are retained.
The retained lower caller constructs the one Y and its common returns. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitCoordinateMatchedR57
open CyclicNormCarrier AbelianTwoSemidirectGeometry E6ZeroOuterCoordinatePeriodsR55
variable {Q S O P : Type} [Group Q] [Group S] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite S] [Finite O] [Finite P]
  (psi : O × P →* MulAut S)

abbrev sameLift (gD : S) (q0 : O × P) : Ambient psi := ⟨gD,q0⟩
abbrev pureActor (q0 : O × P) : Ambient psi := SemidirectProduct.inr q0

theorem split_from_coordinates
    (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho))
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
    (f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (gamma0 q0 : O × P)
    (hgamma0 : coords gamma0 = (1, Multiplicative.ofAdd 1))
    (hq0 : coords q0 = (Multiplicative.ofAdd 1, 1)) (gD : S)
    (L : Subgroup (Ambient psi)) [IsMulCommutative L]
    (hLS : L ≤ normalN psi) (hnoncomm : ¬ IsMulCommutative (normalN psi))
    (hgammaL : (pureActor psi gamma0) ∈ Subgroup.centralizer (L : Set (Ambient psi)))
    (hhL : (sameLift psi gD q0) ∈ Subgroup.centralizer (L : Set (Ambient psi)))
    (hhgamma : Commute (sameLift psi gD q0) (pureActor psi gamma0))
    (c : L) (hpower : (sameLift psi gD q0) ^ f = (c : (Ambient psi)))
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (hrootPower : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = lambda c)
    (hrho : rho.field ≤ K) (hXE : upper.val.field ≤ E)
    (hA : BrauerRealisationInput (Ambient psi))
    (hSub : ∀ H : Subgroup (Ambient psi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho) upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho) hA tau
      (QuotientGroup.mk' (normalN psi) (pureActor psi q0)) = CyclotomicKummerCocycle.complexRatio zeta tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho) upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho) hA tau
      (QuotientGroup.mk' (normalN psi) (pureActor psi gamma0)) = 1) :
    ∃ P : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hq : (coords q0).1 = Multiplicative.ofAdd 1 := congrArg Prod.fst hq0
  obtain ⟨hperiodGamma,hgamma2,hperiodH⟩ :=
    split_periods psi f coords gamma0 q0 hgamma0 hq gD
  have hgen := split_generates psi f coords q0 hq gD
  let e := (outerQuotient psi).trans coords
  have hgamma : e (QuotientGroup.mk' (normalN psi) (pureActor psi gamma0)) =
      (1, Multiplicative.ofAdd 1) := hgamma0
  have hg : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨(x.toAdd.val : ℤ), ?_⟩
    change (Multiplicative.ofAdd (1 : ZMod 2)) ^ (x.toAdd.val : ℤ) = x
    rw [zpow_natCast, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
    rfl
  have hh := E6ZeroSameLiftPeriodsR55.same_right_quotient psi (normalN psi)
    SemidirectProduct.range_inl_eq_ker_rightHom.le gD q0
  exact E6ZeroOrbitSplitTwistedR57.split_from_phase psi
    (graphCover psi f coords) L hLS (pureActor psi gamma0) (pureActor psi q0)
    (sameLift psi gD q0) f (split_graph_cover psi f coords gamma0 hgamma0)
    hnoncomm hgammaL hhL hhgamma hgamma2 hperiodGamma hperiodH hgen c hpower
    e (Multiplicative.ofAdd 1) hgamma hg hh lambda K E hKE hE hLambda zeta htE hrootPower
    rho upper hrho hXE pi hpi hker chiQ hinflate j hj hconj delta labels hlabels hzero
    htransport hform lift hlift hA hSub hBB hBU tau hrelativeGen hphase hgraph

theorem twisted_from_coordinates
    (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho))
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
    (L : Subgroup (Ambient psi)) [IsMulCommutative L]
    (hLS : L ≤ normalN psi) (hnoncomm : ¬ IsMulCommutative (normalN psi))
    (f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod (2*f)))
    (q0 : O × P) (hq0 : coords q0 = Multiplicative.ofAdd 1) (gD : S)
    (gamma : Ambient psi) (c : L)
    (hhL : (sameLift psi gD q0) ∈ Subgroup.centralizer (L : Set (Ambient psi)))
    (hgamma : gamma ^ 2 = 1) (hcGamma : Commute (c : (Ambient psi)) gamma)
    (hpower : (sameLift psi gD q0) ^ f = (c : (Ambient psi)) * gamma)
    (lambda : L →* ℂˣ) (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (hrootPower : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f = lambda c)
    (hrho : rho.field ≤ K) (hXE : upper.val.field ≤ E)
    (hA : BrauerRealisationInput (Ambient psi))
    (hSub : ∀ H : Subgroup (Ambient psi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho) upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho) hA tau
      (QuotientGroup.mk' (normalN psi) (pureActor psi q0)) = CyclotomicKummerCocycle.complexRatio zeta tau.val) :
    ∃ Y : carrier (L ⊔ (⊥ : Subgroup (Ambient psi))) (sameLift psi gD q0) →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ (⊥ : Subgroup (Ambient psi)) from le_sup_left).trans
        (le_carrier (L ⊔ (⊥ : Subgroup (Ambient psi))) (sameLift psi gD q0))) l) = lambda l) ∧
      Y (generator (L ⊔ (⊥ : Subgroup (Ambient psi))) (sameLift psi gD q0)) = Units.map cyclotomicClosure.subtype.toMonoidHom zeta ∧
      ∃ hGamma : gamma ∈ carrier (L ⊔ (⊥ : Subgroup (Ambient psi))) (sameLift psi gD q0),
        Y ⟨gamma, hGamma⟩ = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
        P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hperiod := cyclic_period psi (2*f) coords q0 hq0 gD
  have hgen := cyclic_generates psi (2*f) coords q0 hq0 (1 : S)
  have hh := E6ZeroSameLiftPeriodsR55.same_right_quotient psi (normalN psi)
    SemidirectProduct.range_inl_eq_ker_rightHom.le gD q0
  exact E6ZeroOrbitSplitTwistedR57.twisted_from_phase psi L hLS hnoncomm
    (pureActor psi q0) (sameLift psi gD q0) gamma f c hhL hgamma hcGamma hperiod
    hpower hh hgen lambda K E hKE hE hLambda zeta htE hrootPower
    rho upper hrho hXE pi hpi hker chiQ hinflate j hj hconj delta labels hlabels hzero
    htransport hform lift hlift hA hSub hBB hBU tau hrelativeGen hphase

end Feit.E6ZeroOrbitCoordinateMatchedR57
