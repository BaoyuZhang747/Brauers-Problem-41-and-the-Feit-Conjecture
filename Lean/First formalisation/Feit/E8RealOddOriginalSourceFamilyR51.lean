import Feit.E8RealOddOriginalJordanNormalizerR50
import Feit.E8RealOddOriginalEqualRealFieldsR50

/-! Original source-to-return/reality binding for the SAME real-odd pair.
The canonical rational Jordan dictionary is restricted to its actual
normalizer by the retained coprime-power proof. The lower comparison uses
qMinus(b^-1), matching inverse conjugation in ordinary induction. Both
label transports are derived from the same common cover. Only positive
field powers are source inputs; a simultaneous finite-power representative
handles every integer power. The rational inverter is obtained from the
positive quotient surjection, not supplied as an algebraic lift.

The fixed lambda and its literal induction equation are prior native
Induction outputs, not published source assumptions. Exact original finite
forms, central-duality equations, canonical family and factor graphs remain
attached to the reviewed original source application. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalSourceFamilyR51
open E8RealOddOriginalUnipotentTransportR50 E8RealOddOriginalPairOrbitsR50
open E8RealOddOriginalReturnComparisonR50 E8RealOddOriginalJordanNormalizerR50
open E8RealOddOriginalFixedQuotientR50

/-- A single nonnegative power represents both actual finite actors. -/
theorem original_nonnegative_pair_power
    {G M : Type*} [Group G] [Finite G] [Group M] [Finite M]
    (phiUpper : MulAut G) (phiLower : MulAut M) (z : ℤ) :
    ∃ k : ℕ, phiUpper ^ k = phiUpper ^ z ∧ phiLower ^ k = phiLower ^ z := by
  letI : Finite (MulAut G) :=
    Finite.of_injective (fun f : MulAut G => (f : G → G)) DFunLike.coe_injective
  letI : Finite (MulAut M) :=
    Finite.of_injective (fun f : MulAut M => (f : M → M)) DFunLike.coe_injective
  have hm : (phiUpper, phiLower) ^ z ∈ Subgroup.zpowers (phiUpper, phiLower) :=
    Subgroup.zpow_mem_zpowers _ _
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hm
  refine ⟨k, ?_, ?_⟩
  · simpa using congrArg Prod.fst hk
  · simpa using congrArg Prod.snd hk

section Original
variable {G M Geometric Cplus B T Q : Type*}
  [Group G] [Finite G] [Group M] [Finite M] [Group Geometric]
  [Group Cplus] [Finite Cplus] [Group B] [Group Q]
  (C : Subgroup M) [C.Normal]
  (D : Source Cplus C B) (S : CentralSeries D T)
  (s : Geometric) (F : Geometric →* Geometric)
  (parameter : T → Geometric) (power : T → ℕ)
  (hparameter : ∀ t, parameter t = s ^ power t)
  (hcoprime : ∀ t, (power t).Coprime (orderOf s))
  (hinjective : Function.Injective parameter)

variable
  (movePlus : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric) → T → T) (actPlus : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric) → D.plus → D.plus)
  (hmovePlus : ∀ a t, parameter (movePlus a t) = a.val * parameter t * a.val⁻¹)
  (character : T → D.plus → Irr G)
  (labelTransport : fixed F → D.plus → D.plus → Prop)
  (hcanonical : ∀ t t' u u', character t u = character t' u' ↔
    ∃ a : fixed F, a.val * parameter t' * a.val⁻¹ = parameter t ∧ labelTransport a u u')
  (hlabel : ∀ a u u', labelTransport ⟨a.val, a.property.2⟩ u u' ↔ u = actPlus a u')
  (qPlus : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric) →* Q) (qMinus : M →* Q)
  (hqPlus : Function.Surjective qPlus) (hqMinus : Function.Surjective qMinus)
  (moveMinus : M → T → T) (actMinus : M → D.minus → D.minus)
  (hmove : ∀ a b, qPlus a = qMinus b⁻¹ → ∀ t, movePlus a t = moveMinus b t)
  (reindex : ∀ a b, qPlus a = qMinus b⁻¹ → B → B)
  (hPlus : ∀ a b h v x,
    (actPlus a v).val (D.piPlus x) = v.val (D.piPlus (reindex a b h x)))
  (hMinus : ∀ a b h v x,
    (actMinus b v).val (D.piMinus x) = v.val (D.piMinus (reindex a b h x)))
  (chi : OrdinaryIrreducibleCharacter G)
  (beta : OrdinaryIrreducibleCharacter C) (lambda : OrdinaryIrreducibleCharacter M)
  (hInd : lambda.character = inducedCharacterFunction C beta.character)
  (hUpperBrauer : BrauerRealisationInput G)
  (hPlusBrauer : BrauerRealisationInput Cplus) (hLowerBrauer : BrauerRealisationInput C)
  (phiUpper : MulAut G) (phiLower : MulAut M)
  (hstable : ∀ k : ℕ, ∀ x : M, (phiLower ^ k) x ∈ C ↔ x ∈ C)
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
    InductionTransport.subgroupEquiv (phiLower ^ k) C C (hstable k) (D.piMinus x))
  (hFieldPlus : ∀ k v x, (fieldLabelPlus k v).val x = v.val (fieldPlus k x))
  (hFieldMinus : ∀ k v, (fieldLabelMinus k v).val =
    Irr.domainConjugate (InductionTransport.subgroupEquiv (phiLower ^ k) C C (hstable k)) v.val)
  (hchi : Irr.ofOrdinary chi = character t0 u)
  (hCoefficient : ∀ sigma, Irr.galoisConjugate hUpperBrauer sigma (character t0 u) =
    character (tSigma sigma) (sigmaPlus sigma u))
  (hField : ∀ k : ℕ, Irr.domainConjugate (phiUpper ^ k) (character t0 u) =
    character (tField k) (fieldLabelPlus k u))
  (hbeta : Irr.ofOrdinary beta = (sameLabel D u).val.twist (S.epsilon t0))
  (hAct : ∀ b v, (actMinus b v).val =
    Irr.domainConjugate (NormalInductionCriterion.normalConjugation C b) v.val)
  (hCoeffLine : ∀ sigma, LinearCharacterGalois.coefficient sigma (S.epsilon t0) =
    S.epsilon (tSigma sigma))
  (hFieldLine : ∀ k : ℕ, (S.epsilon t0).comp
    (InductionTransport.subgroupEquiv (phiLower ^ k) C C (hstable k)).toMonoidHom =
      S.epsilon (tField k))
  (hConjLine : ∀ b t, (S.epsilon t).comp
    (NormalInductionCriterion.normalConjugation C b).toMonoidHom = S.epsilon (moveMinus b t))
  (inverter : Q)
  (hInverterMove : ∀ a : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric), qPlus a = inverter → tSigma closureConjugation = movePlus a t0)
  (hInverterLabel : ∀ a : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric), qPlus a = inverter → actPlus a u = u)
  (hRealLabel : ∀ x : Cplus,
    closureConjugation (u.val.closureValue x) = u.val.closureValue x)

include hparameter hcoprime hinjective hmovePlus hcanonical hlabel hqPlus hqMinus
  hmove reindex hPlus hMinus hInd hSigmaPlus hSigmaMinus hSquarePlus hSquareMinus
  hFieldPlus hFieldMinus hchi hCoefficient hField hbeta hAct hCoeffLine hFieldLine hConjLine
  hInverterMove hInverterLabel hRealLabel in
/-- The fixed original pair has every coefficient/integer-field return and
real upper values. All desired equality-of-return and reality conclusions
are derived from source covariance, the native induction equation and the
same common cover. -/
theorem original_source_returns_and_reality :
    (∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (z : ℤ),
      (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter ((phiUpper ^ z) g)) ↔
        ∀ x, sigma (lambda.closureCharacter x) = lambda.closureCharacter ((phiLower ^ z) x)) ∧
      ∀ g, closureConjugation (chi.closureCharacter g) = chi.closureCharacter g := by
  let J := originalJordanSource D s F parameter power hparameter hcoprime hinjective
    movePlus actPlus hmovePlus character labelTransport hcanonical hlabel
  have hqInv : Function.Surjective (fun b : M => qMinus b⁻¹) := by
    intro a
    obtain ⟨b, hb⟩ := hqMinus a
    exact ⟨b⁻¹, by simpa only [inv_inv] using hb⟩
  have hSigmaLabel (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
      (sameLabel D (sigmaPlus sigma u)).val =
        Irr.galoisConjugate hLowerBrauer sigma (sameLabel D u).val := by
    rw [E8RealOddOriginalTwistReturnsR50.original_cyclotomic_equivariant D
      hPlusBrauer hLowerBrauer sigma (sigmaPlus sigma) (sigmaMinus sigma)
      (hSigmaPlus sigma) (hSigmaMinus sigma), hSigmaMinus]
  have hFieldLabel (k : ℕ) : (sameLabel D (fieldLabelPlus k u)).val =
      Irr.domainConjugate (InductionTransport.subgroupEquiv (phiLower ^ k) C C (hstable k))
        (sameLabel D u).val := by
    have he := original_field_equivariant D (fieldB k) (fieldPlus k)
      (InductionTransport.subgroupEquiv (phiLower ^ k) C C (hstable k))
      (hSquarePlus k) (hSquareMinus k) (fieldLabelPlus k) (fieldLabelMinus k)
      (hFieldPlus k) (fun v x => by rw [hFieldMinus, Irr.domainConjugate_apply]) u
    rw [he, hFieldMinus]
  constructor
  · intro sigma z
    obtain ⟨k, hkUpper, hkLower⟩ := original_nonnegative_pair_power phiUpper phiLower z
    have hr := original_combined_return C D S qPlus (fun b : M => qMinus b⁻¹)
      hqPlus hqInv movePlus moveMinus actPlus actMinus hmove reindex hPlus hMinus
      J chi beta lambda hInd hUpperBrauer hLowerBrauer sigma
      (phiUpper ^ k) (phiLower ^ k) (hstable k) t0 (tSigma sigma) (tField k)
      u (sigmaPlus sigma u) (fieldLabelPlus k u) hchi (hCoefficient sigma) (hField k)
      hbeta (hSigmaLabel sigma) (hFieldLabel k) hAct (hCoeffLine sigma)
      (hFieldLine k) hConjLine
    simpa only [hkUpper, hkLower] using hr
  · have hReal : sigmaPlus closureConjugation u = u := by
      apply Subtype.ext
      apply Irr.ext
      intro x
      rw [hSigmaPlus, Irr.galoisConjugate_apply]
      simpa only [Irr.closureValue_coe] using
        congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hRealLabel x)
    have hConjugation : Irr.galoisConjugate hUpperBrauer closureConjugation
        (J.character t0 u) = J.character (tSigma closureConjugation) u := by
      change Irr.galoisConjugate hUpperBrauer closureConjugation
        (character t0 u) = character (tSigma closureConjugation) u
      rw [hCoefficient, hReal]
    obtain ⟨a, ha⟩ := hqPlus inverter
    exact E8RealOddOriginalEqualRealFieldsR50.original_upper_real D movePlus actPlus
      J chi hUpperBrauer t0 (tSigma closureConjugation) u hchi hConjugation a
      (hInverterMove a ha) (hInverterLabel a ha)

end Original
set_option pp.maxSteps 20000 in
#check original_nonnegative_pair_power
set_option pp.maxSteps 20000 in
#check original_source_returns_and_reality
end Feit.E8RealOddOriginalSourceFamilyR51
