import Feit.E6ZeroSplitTwistedMatchedR55
import Feit.E6ZeroNeutralRootPowerR55

/-! Use the SAME neutral cyclic generator and transported line in the
original split/twisted caller. The standard phase is fixed by the SAME
upper-selected index s; its lower power is derived, not supplied.
The remaining geometry, normal trace and full cover actor stay explicit.
The g below is the CYCLIC generator, not the separately named Lang lift h. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralPhaseCallersR55
open CyclicNormCarrier
universe u

def standardPhase (a : ℕ) (s : Fin (2 ^ a)) : cyclotomicClosureˣ :=
  CyclicNormReturnExponent.rootUnit a
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a)) ^ s.val

/-- Membership of the actual standard root power, using the exact
original ambient cyclotomic-field containment. -/
theorem standardPhase_mem (a : ℕ) (s : Fin (2 ^ a))
    (E : IntermediateField ℚ ℂ) (hambient : cyclotomicField (24 * 2 ^ a) ≤ E) :
    (standardPhase a s : ℂ) ∈ E := by
  change ((CanonicalCyclicExtension.primitiveRoot (24 * 2 ^ a) : ℂ) ^ s.val) ∈ E
  apply hambient
  apply (cyclotomicField (24 * 2 ^ a)).toSubalgebra.pow_mem
  exact mem_cyclotomicField_of_pow_eq_one
    (congrArg (fun z : cyclotomicClosure => (z : ℂ))
      (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a)).pow_eq_one)

/-- Restrict the SAME lambda to the powers of its actual generator only
to invoke the passed neutral power theorem. No new line is selected. -/
theorem standardPhase_power
    {L : Type*} [Group L] (g : L) (lambda : L →* ℂˣ)
    (a m kappa f : ℕ) [NeZero kappa] (s : Fin (2 ^ a))
    (hf : f = m * 2 ^ a)
    (hvalue : lambda g = CyclicComplexPairingR3.complexRoot (24 * kappa)) :
    (Units.map cyclotomicClosure.subtype.toMonoidHom (standardPhase a s)) ^ f =
      lambda ((g ^ kappa) ^ (m * s.val)) := by
  have he := E6ZeroNeutralRootPowerR55.neutral_prescribed_power g
    (lambda.comp (Subgroup.zpowers g).subtype) kappa hvalue a m s
  change (Units.map cyclotomicClosure.subtype.toMonoidHom (standardPhase a s)) ^
    (m * 2 ^ a) = lambda ((g ^ kappa) ^ (m * s.val)) at he
  rw [hf]
  exact he

variable {A N Q : Type u} [Group A] [Finite A] [Group N] [Finite N]
  [Group.IsPerfect N] [Group Q]

theorem split_from_neutral_phase
    (S D D0 L Delta : Subgroup A) [S.Normal] [D.Normal] [D0.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hSD : S ≤ D) (hLS : L ≤ S) (hDD : Delta ≤ D)
    (hSDDelta : S ⊔ Delta = D)
    (gamma phi h : A) (f a m kappa : ℕ) [NeZero kappa]
    (s : Fin (2 ^ a)) (hf : f = m * 2 ^ a)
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
    (g : L) (hpower : h ^ f = (((g ^ kappa) ^ (m * s.val) : L) : A))
    {F Gamma : Type u} [Group F] [Group Gamma]
    (e : A ⧸ D ≃* F × Gamma) (graphGen : Gamma)
    (hgamma : e (QuotientGroup.mk' D gamma) = (1,graphGen))
    (hg : Subgroup.zpowers graphGen = ⊤)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (lambda : L →* ℂˣ)
    (hvalue : lambda g = CyclicComplexPairingR3.complexRoot (24 * kappa))
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (hambient : cyclotomicField (24 * 2 ^ a) ≤ E)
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
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio (standardPhase a s) tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D gamma) = 1) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let c : L := (g ^ kappa) ^ (m * s.val)
  have htE := standardPhase_mem a s E hambient
  have halpha := standardPhase_power g lambda a m kappa f s hf hvalue
  exact E6ZeroSplitTwistedMatchedR55.split_from_phase
    S D D0 L Delta hSD hLS hDD hSDDelta gamma phi h f hD0 hc hdisjoint hnoncomm
    hgammaL hgammaDelta hhL hhDelta hhgamma hgamma2 hperiodGamma hperiodH hgen c hpower
    e graphGen hgamma hg hh lambda K E hKE hE hLambda (standardPhase a s) htE halpha
    pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi hSi theta X
    htheta hXE hX hXQ hA hSub hBB hBU tau hrelativeGen hphase hgraph

theorem twisted_from_neutral_phase
    (S D L Delta : Subgroup A) [S.Normal] [D.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hSD : S ≤ D) (hLS : L ≤ S) (hDD : Delta ≤ D)
    (hSDDelta : S ⊔ Delta = D)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : L ⊓ Delta = ⊥) (hnoncomm : ¬ IsMulCommutative S)
    (phi h gamma : A) (f a m kappa : ℕ) [NeZero kappa]
    (s : Fin (2 ^ a)) (hf : f = m * 2 ^ a) (g : L)
    (hhL : h ∈ Subgroup.centralizer (L : Set A))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set A))
    (hgamma : gamma ^ 2 = 1) (hcGamma : Commute (((g ^ kappa) ^ (m * s.val) : L) : A) gamma)
    (hperiod : period D h = 2 * f) (hpower : h ^ f = (((g ^ kappa) ^ (m * s.val) : L) : A) * gamma)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D phi) = ⊤)
    (lambda : L →* ℂˣ)
    (hvalue : lambda g = CyclicComplexPairingR3.complexRoot (24 * kappa))
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lambda l : ℂ)) = K)
    (hambient : cyclotomicField (24 * 2 ^ a) ≤ E)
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
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio (standardPhase a s) tau.val) :
    ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion ((show L ≤ L ⊔ Delta from le_sup_left).trans
        (le_carrier (L ⊔ Delta) h)) l) = lambda l) ∧
      Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom (standardPhase a s) ∧
      ∃ hGamma : gamma ∈ carrier (L ⊔ Delta) h,
        Y ⟨gamma, hGamma⟩ = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let c : L := (g ^ kappa) ^ (m * s.val)
  have htE := standardPhase_mem a s E hambient
  have halpha := standardPhase_power g lambda a m kappa f s hf hvalue
  exact E6ZeroSplitTwistedMatchedR55.twisted_from_phase
    S D L Delta hSD hLS hDD hSDDelta hc hdisjoint hnoncomm phi h gamma f c
    hhL hhDelta hgamma hcGamma hperiod hpower hh hgen lambda K E hKE hE hLambda
    (standardPhase a s) htE halpha pi hpi hker chiN chiQ hinflate j hj hrange
    lift hlift i hi hSi theta X htheta hXE hX hXQ hA hSub hBB hBU tau hrelativeGen hphase

end Feit.E6ZeroNeutralPhaseCallersR55
