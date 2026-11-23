import Feit.E8RealOddOriginalInducedCallerR51
import Feit.E8RealOddOriginalFixedFieldPowerR50
import Feit.E8RealOddOriginalLiteralLowerProperR51

/-! The remaining same-model attachment in the accepted real-odd application.
The original positive/negative fixed-model square constructs the actual
inner field power. The positive-side centralizer and the exact dual/Lang
cardinalities construct properness of the literal lower M.

The retained induced-source caller already constructs the lower character,
its induction equation, every return and reality, and the prescribed odd
actor realization. This theorem reuses it; no ancestor proof is repeated.
It assumes neither M<top nor the inner-power outcome, nor lambda, matched
data, common returns or equal fields. Its remaining geometry, common-cover,
canonical-Jordan and central-duality arguments still require the precise
original source/model attachment. They are not thereby declared published
background. This is one real-odd branch constructor, not the E8 family.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddFixedModelSourceR54
open E8RealOddOriginalUnipotentTransportR50 E8RealOddOriginalPairOrbitsR50
open E8RealOddOriginalFixedQuotientR50 E8RealOddOriginalActorCoordinatesR50

section Original
variable {G Geometric Cplus B T Q : Type*}
  [Group G] [Finite G] [IsSimpleGroup G] [Group Geometric]
  [Group Cplus] [Finite Cplus] [Group B] [Group Q]
  (M : Subgroup G) (C : Subgroup M) [C.Normal]
  (D : Source Cplus C B) (S : CentralSeries D T)
  (s : Geometric) (F : Geometric →* Geometric)
  (parameter : T → Geometric) (power : T → ℕ)
  (hparameter : ∀ t, parameter t = s ^ power t)
  (hcoprime : ∀ t, (power t).Coprime (orderOf s))
  (hinjective : Function.Injective parameter)


variable
  (movePlus : (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric) → T → T) (actPlus : (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric) → D.plus → D.plus)
  (hmovePlus : ∀ a t, parameter (movePlus a t) = a.val * parameter t * a.val⁻¹)
  (character : T → D.plus → Irr G)
  (labelTransport : fixed F → D.plus → D.plus → Prop)
  (hcanonical : ∀ t t' u u', character t u = character t' u' ↔
    ∃ a : fixed F, a.val * parameter t' * a.val⁻¹ = parameter t ∧ labelTransport a u u')
  (hlabel : ∀ a u u', labelTransport ⟨a.val, a.property.2⟩ u u' ↔ u = actPlus a u')
  (qPlus : (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric) →* Q) (qMinus : M →* Q)
  (hqPlus : Function.Surjective qPlus) (hqMinus : Function.Surjective qMinus)
  (moveMinus : M → T → T) (actMinus : M → D.minus → D.minus)
  (hmove : ∀ a b, qPlus a = qMinus b⁻¹ → ∀ t, movePlus a t = moveMinus b t)
  (reindex : ∀ a b, qPlus a = qMinus b⁻¹ → B → B)
  (hPlus : ∀ a b h v x,
    (actPlus a v).val (D.piPlus x) = v.val (D.piPlus (reindex a b h x)))
  (hMinus : ∀ a b h v x,
    (actMinus b v).val (D.piMinus x) = v.val (D.piMinus (reindex a b h x)))
  (chi : OrdinaryIrreducibleCharacter G)
  (hUpperBrauer : BrauerRealisationInput G)
  (hPlusBrauer : BrauerRealisationInput Cplus) (hLowerBrauer : BrauerRealisationInput C)
  (phiUpper : MulAut G) (hMstable : ∀ g, phiUpper g ∈ M ↔ g ∈ M)
  (hstable : ∀ k : ℕ, ∀ x : M, ((InductionTransport.subgroupEquiv phiUpper M M hMstable) ^ k) x ∈ C ↔ x ∈ C)
  (t0 : T) (u : D.plus)
  (tSigma : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → T)
  (sigmaPlus : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → D.plus → D.plus)
  (sigmaMinus : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → D.minus → D.minus)
  (hSigmaPlus : ∀ sigma v,
    (sigmaPlus sigma v).val = Irr.galoisConjugate hPlusBrauer sigma v.val)
  (hSigmaMinus : ∀ sigma v,
    (sigmaMinus sigma v).val = Irr.galoisConjugate hLowerBrauer sigma v.val)
  (tField : ℕ → T) (fieldLabelPlus : ℕ → D.plus → D.plus)
  (fieldLabelMinus : ℕ → D.minus → D.minus)
  (fieldB : ℕ → B → B) (fieldPlus : ℕ → Cplus → Cplus)
  (hSquarePlus : ∀ k x, D.piPlus (fieldB k x) = fieldPlus k (D.piPlus x))
  (hSquareMinus : ∀ k x, D.piMinus (fieldB k x) =
    InductionTransport.subgroupEquiv ((InductionTransport.subgroupEquiv phiUpper M M hMstable) ^ k) C C (hstable k) (D.piMinus x))
  (hFieldPlus : ∀ k v x, (fieldLabelPlus k v).val x = v.val (fieldPlus k x))
  (hFieldMinus : ∀ k v, (fieldLabelMinus k v).val =
    Irr.domainConjugate (InductionTransport.subgroupEquiv ((InductionTransport.subgroupEquiv phiUpper M M hMstable) ^ k) C C (hstable k)) v.val)
  (hchi : Irr.ofOrdinary chi = character t0 u)
  (hCoefficient : ∀ sigma, Irr.galoisConjugate hUpperBrauer sigma (character t0 u) =
    character (tSigma sigma) (sigmaPlus sigma u))
  (hField : ∀ k : ℕ, Irr.domainConjugate (phiUpper ^ k) (character t0 u) =
    character (tField k) (fieldLabelPlus k u))
  (hAct : ∀ b v, (actMinus b v).val =
    Irr.domainConjugate (NormalInductionCriterion.normalConjugation C b) v.val)
  (hCoeffLine : ∀ sigma, LinearCharacterGalois.coefficient sigma (S.epsilon t0) =
    S.epsilon (tSigma sigma))
  (hFieldLine : ∀ k : ℕ, (S.epsilon t0).comp
    (InductionTransport.subgroupEquiv ((InductionTransport.subgroupEquiv phiUpper M M hMstable) ^ k) C C (hstable k)).toMonoidHom =
      S.epsilon (tField k))
  (hConjLine : ∀ b t, (S.epsilon t).comp
    (NormalInductionCriterion.normalConjugation C b).toMonoidHom = S.epsilon (moveMinus b t))
  (inverter : Q)
  (hInverterMove : ∀ a : (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric), qPlus a = inverter → tSigma closureConjugation = movePlus a t0)
  (hInverterLabel : ∀ a : (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric), qPlus a = inverter → actPlus a u = u)
  (hRealLabel : ∀ x : Cplus,
    closureConjugation (u.val.closureValue x) = u.val.closureValue x)


variable
  (hnonabelian : ¬ IsMulCommutative G)
  (E0 : Subgroup (MulAut G ⧸ innerAutomorphisms G))
  (hE0 : E0 ≤ chi.automorphismStabilizer.map (outerAutomorphismMap G))
  (hodd : Odd (Nat.card E0))
  (f : ℕ) (horder : orderOf (outerAutomorphismMap G phiUpper) = f)
  (n : G) (hn : n ∈ M)
  (hgen : Subgroup.zpowers (outerAutomorphismMap G phiUpper) = ⊤)
  (hA : BrauerRealisationInput (actor E0))
  (hH : BrauerRealisationInput (lower M phiUpper E0))


variable
  (induction : E8OriginalCentralTwistR49.Source (T := Geometric) (conjugationAction C)
    (Irr.ofOrdinary (E8RealOddOriginalInductionR50.beta C
      (sameLabel D u).val.realization (S.epsilon t0)))
    (Irr.ofOrdinary (sameLabel D u).val.realization))
  (hIndParameter : induction.parameter = s)
  (hkerMinus : qMinus.ker = C)
  (hkerPlus : qPlus.ker =
    (Subgroup.centralizer (Set.singleton s : Set Geometric)).comap (Subgroup.subtype (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric)))
  (hIndMove : ∀ (b : M) (a : (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric)), qPlus a = qMinus b →
    induction.move b induction.parameter = a.val⁻¹ * induction.parameter * a.val)

variable {Gbar Splus : Type*} [Group Gbar] [Group Splus] [Finite Splus]
  (j : G →* Gbar) (hj : Function.Injective j) (Fp : MulAut Gbar)
  (hfieldSquare : ∀ x, j (phiUpper x) = Fp (j x))
  (hnegativeFixed : ∀ x : G, (j n)⁻¹ * (Fp ^ f) (j x) * j n = j x)
  (sPlus : Splus) (hsPlus : sPlus ≠ 1)
  (hcentrePlus : Subgroup.center Splus = ⊥)
  (hdualCard : Nat.card C = Nat.card (Subgroup.centralizer ({sPlus} : Set Splus)))
  (hLangCard : Nat.card G = Nat.card Splus)

include hnonabelian hparameter hcoprime hinjective hmovePlus hcanonical hlabel hqPlus hqMinus
  hmove reindex hPlus hMinus hSigmaPlus hSigmaMinus hSquarePlus hSquareMinus
  hFieldPlus hFieldMinus hchi hCoefficient hField hAct hCoeffLine hFieldLine hConjLine
  hInverterMove hInverterLabel hRealLabel hE0 hodd horder hn hgen hA hH
  hj hfieldSquare hnegativeFixed hsPlus hcentrePlus hdualCard hLangCard
  induction hIndParameter hkerMinus hkerPlus hIndMove in
theorem original_fixed_model_source_realization :
    ∃ R : CyclotomicMatchedPairRealization G chi (actor E0),
      R.pair.alpha.field = chi.field := by
  have hM : M < ⊤ :=
    E8RealOddOriginalLiteralLowerProperR51.original_literal_lower_proper
      M C sPlus hsPlus hcentrePlus hdualCard hLangCard
  have hpower : phiUpper ^ f = MulAut.conj n :=
    E8RealOddOriginalFixedFieldPowerR50.original_fixed_model_power
      j hj phiUpper Fp hfieldSquare f n hnegativeFixed
  exact E8RealOddOriginalInducedCallerR51.original_induced_source_realization
    M C D S s F parameter power hparameter hcoprime hinjective movePlus actPlus
    hmovePlus character labelTransport hcanonical hlabel qPlus qMinus hqPlus hqMinus
    moveMinus actMinus hmove reindex hPlus hMinus chi
    hUpperBrauer hPlusBrauer hLowerBrauer phiUpper hMstable hstable t0 u tSigma
    sigmaPlus sigmaMinus hSigmaPlus hSigmaMinus tField fieldLabelPlus fieldLabelMinus
    fieldB fieldPlus hSquarePlus hSquareMinus hFieldPlus hFieldMinus hchi hCoefficient
    hField hAct hCoeffLine hFieldLine hConjLine inverter hInverterMove hInverterLabel
    hRealLabel hnonabelian E0 hE0 hodd hM f horder n hn hpower hgen hA hH
    induction hIndParameter hkerMinus hkerPlus hIndMove

end Original
set_option pp.maxSteps 20000 in
#check original_fixed_model_source_realization
end Feit.E8RealOddFixedModelSourceR54
