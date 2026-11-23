import Feit.EvenDOriginalA2UnitLeviR48
import Feit.EvenDOriginalA2MiddleLeviR48
import Feit.EvenDTrialityA2InvarianceR44

/-! The original Case2 A2 family, all THREE labels. The actual three-label
support/degree data derive the middle coefficient2, while ordinary series
covariance and distinct degrees derive full actor invariance for both upper
and lower labels. The two unit labels and the middle4 minus3 construction
then give the same original full-stabilizer matched conclusion for every
label. Raw geometric and published ordinary source inputs remain explicit;
the exact original M intersection and lower beta trace are retained;
no individual invariance, middle coefficient, virtual or matched conclusion
is supplied as a premise. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalA2AllLabelsLeviR48
open VirtualFiberProduct F4EqualVirtualProjectorR35 IsotypicStabilizerTraceR2
open EvenDOriginalBranchEmbeddingR46 EvenDTrialityA2InvarianceR44

variable {S B GU CohLower : Type} [Group S] [Group B] [Group GU] [Group CohLower]
  [Finite S] [Finite B] [Finite GU] [Finite CohLower]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (TU : Subgroup GU) (TL : Subgroup CohLower) (etaU : Irr TU) (etaL : Irr TL)
  (jU : S ⋊[a] B →* stabilizer TU etaU)
  (jL : M ⋊[b] B →* stabilizer TL etaL)
  (omegaU : VirtualCharacter GU) (omegaL : VirtualCharacter CohLower)

local instance : Fintype TU := Fintype.ofFinite _
local instance : Fintype TL := Fintype.ofFinite _
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (M ⋊[b] B) :=
  Finite.of_equiv (M × B) SemidirectProduct.equivProd.symm

local notation "U" => projected TU etaU jU omegaU
local notation "W" => projected TL etaL jL omegaL
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "betaN" => EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab


include hab in
theorem original_all_three_labels_full_stabilizer_Levi
    (hdegreeU : etaU.degree=1) (hdegreeL : etaL.degree=1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (htraceU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)=
        VirtualCharacter.character RU n)
    (htraceL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl m)) * t)=
        VirtualCharacter.character RL m)
    (chi : Label → Irr S) (beta : Label → Irr M)
    (epsilon q delta : ℤ) (hepsilon : epsilon*epsilon=1)
    (hq : 2≤q) (hdelta : delta=1 ∨ delta= -1)
    (hdegreeBeta : ∀ l, ((beta l).degree : ℤ)=degree q delta l)
    (scale : ℚ) (hscale : scale≠0)
    (hdegreeChi : ∀ l, ((chi l).degree : ℚ)=scale*(degree q delta l : ℚ))
    (hseriesChi : ∀ z l, Irr.domainConjugate (a z) (chi l) ∈ Set.range chi)
    (hseriesBeta : ∀ z l, Irr.domainConjugate (b z) (beta l) ∈ Set.range beta)
    (hsupport : RL.support ⊆ {beta .trivial,beta .middle,beta .steinberg})
    (htrivial : RL (beta .trivial)=1) (hsteinberg : RL (beta .steinberg)=delta)
    (hdegreeRL : VirtualCharacter.degree RL=delta*(q+delta)*(q^2+delta*q+1))
    (htrans : ∀ l, RU (chi l)=epsilon*RL (beta l))
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g=(z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g=(z : ℂ))
    (hetaU : ∀ l, etaU.field ≤ (beta l).field)
    (hetaL : ∀ l, etaL.field ≤ (beta l).field)
    (Actor : Subgroup ((S ⋊[a] B) ⧸ N)) (hindex : Actor.index=3)
    (G2 : EvenDOriginalPreimageSourceR48.Source N L Actor
      (EvenDOriginalVirtualMatchedR44.upper a (chi .middle)) (betaN (beta .middle)))
    (hproper : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)
    (hfields : ∀ l, (chi l).field ≤ (beta l).field)
    (hfull : ∀ l, ∀ f : fullAmbient (chi l), ∃ n : S, ∃ z : B,
      f.val=MulAut.conj n * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∀ l, ∃ P : CyclotomicMatchedPairRealization S (chi l).realization (fullAmbient (chi l)),
      ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
        (∀ m, P.pair.alpha.character (f m)=(beta l).realization.character m) ∧
        P.pair.alpha.field=(beta l).field := by
  have hdegreeBetaQ (l : Label) : ((beta l).degree : ℚ)=(1 : ℚ)*(degree q delta l : ℚ) := by
    rw [one_mul]
    exact_mod_cast hdegreeBeta l
  have hdegInjective := character_degree_injective q delta hq hdelta beta 1
    (by norm_num) hdegreeBetaQ
  have hbetaInjective : Function.Injective beta := by
    intro l m h
    exact hdegInjective (congrArg (fun rho : Irr M => rho.degree) h)
  have hb01 : beta .trivial ≠ beta .middle :=
    fun h => (by decide : Label.trivial ≠ Label.middle) (hbetaInjective h)
  have hb02 : beta .trivial ≠ beta .steinberg :=
    fun h => (by decide : Label.trivial ≠ Label.steinberg) (hbetaInjective h)
  have hb12 : beta .middle ≠ beta .steinberg :=
    fun h => (by decide : Label.middle ≠ Label.steinberg) (hbetaInjective h)
  have hmiddle : RL (beta .middle)=2 :=
    EvenDTrialityA2DegreeR43.middle_coefficient_two RL
      (beta .trivial) (beta .middle) (beta .steinberg) hb01 hb02 hb12
      hsupport q delta hq hdelta
      (by simpa only [degree] using hdegreeBeta .trivial)
      (by simpa only [degree] using hdegreeBeta .middle)
      (by simpa only [degree] using hdegreeBeta .steinberg)
      htrivial hsteinberg hdegreeRL
  have hchi (z : B) (l : Label) (n : S) : chi l (a z n)=chi l n :=
    full_actor_invariant q delta hq hdelta chi scale hscale hdegreeChi a hseriesChi z l n
  have hbeta (z : B) (l : Label) (m : M) : beta l (b z m)=beta l m :=
    full_actor_invariant q delta hq hdelta beta 1 (by norm_num) hdegreeBetaQ b hseriesBeta z l m
  have hunit (l : Label) (hl : RL (beta l)*RL (beta l)=1) :
      ∃ P : CyclotomicMatchedPairRealization S (chi l).realization (fullAmbient (chi l)),
        ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
        (∀ m, P.pair.alpha.character (f m)=(beta l).realization.character m) ∧
        P.pair.alpha.field=(beta l).field :=
    EvenDOriginalA2UnitLeviR48.original_unit_full_stabilizer_Levi
      a M b hab TU TL etaU etaL jU jL omegaU omegaL hdegreeU hdegreeL RU RL htraceU htraceL
      (chi l) (beta l) epsilon (RL (beta l)) hepsilon hl (htrans l) rfl
      hintsU hintsL (hetaU l) (hetaL l) hproper hcentre houter
      (fun z n => hchi z l n) (fun z m => hbeta z l m) (hfields l) (hfull l) hBrauer
  intro l
  cases l with
  | trivial => exact hunit .trivial (by rw [htrivial]; norm_num)
  | steinberg =>
      exact hunit .steinberg (by rw [hsteinberg]; rcases hdelta with rfl | rfl <;> norm_num)
  | middle =>
      exact EvenDOriginalA2MiddleLeviR48.original_middle_full_stabilizer_Levi
        a M b hab TU TL etaU etaL jU jL omegaU omegaL hdegreeU hdegreeL RU RL htraceU htraceL
        (chi .middle) (beta .middle) epsilon hepsilon
        (by simpa only [hmiddle] using htrans .middle) hmiddle
        hintsU hintsL (hetaU .middle) (hetaL .middle) Actor hindex G2 hproper hcentre houter
        (fun z n => hchi z .middle n) (fun z m => hbeta z .middle m)
        (hfields .middle) (hfull .middle) hBrauer

end Feit.EvenDOriginalA2AllLabelsLeviR48
