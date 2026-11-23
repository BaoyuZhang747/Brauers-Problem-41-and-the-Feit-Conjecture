import Feit.E8RealOddOriginalSourceCallerR51
import Feit.E8RealOddOriginalInductionR50

/-! Choose the SAME induced lower character internally, then apply the
original source-to-actor conclusion. The selected unipotent character is
the native sameLabel transport; its central twist is the literal beta.
The positive rational quotient lift and centralizer derive its inertia.
No lambda, irreducibility, induction equation, return equality, equal
field, invariance, reality or matched-pair outcome is a source assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalInducedCallerR51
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
  (hodd : Odd (Nat.card E0)) (hM : M < ⊤)
  (f : ℕ) (horder : orderOf (outerAutomorphismMap G phiUpper) = f)
  (n : G) (hn : n ∈ M) (hpower : phiUpper ^ f = MulAut.conj n)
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

include hnonabelian hparameter hcoprime hinjective hmovePlus hcanonical hlabel hqPlus hqMinus
  hmove reindex hPlus hMinus hSigmaPlus hSigmaMinus hSquarePlus hSquareMinus
  hFieldPlus hFieldMinus hchi hCoefficient hField hAct hCoeffLine hFieldLine hConjLine
  hInverterMove hInverterLabel hRealLabel hE0 hodd hM horder hn hpower hgen hA hH
  induction hIndParameter hkerMinus hkerPlus hIndMove in
theorem original_induced_source_realization :
    ∃ R : CyclotomicMatchedPairRealization G chi (actor E0),
      R.pair.alpha.field = chi.field := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  let v := (sameLabel D u).val.realization
  let beta := E8RealOddOriginalInductionR50.beta C v (S.epsilon t0)
  obtain ⟨lambda, hInd⟩ := E8RealOddOriginalInductionR50.exists_original_induced
    C v (S.epsilon t0) induction qMinus hkerMinus qPlus hqPlus (Subgroup.subtype (Subgroup.normalizer (Subgroup.centralizer (Set.singleton s : Set Geometric) : Set Geometric) ⊓ fixed F : Subgroup Geometric))
    (Subgroup.centralizer (Set.singleton s : Set Geometric)) hkerPlus
    (by rw [hIndParameter]; rfl) hIndMove
  have hbeta : Irr.ofOrdinary beta = (sameLabel D u).val.twist (S.epsilon t0) := rfl
  exact E8RealOddOriginalSourceCallerR51.original_source_realization
    M C D S s F parameter power hparameter hcoprime hinjective movePlus actPlus
    hmovePlus character labelTransport hcanonical hlabel qPlus qMinus hqPlus hqMinus
    moveMinus actMinus hmove reindex hPlus hMinus chi beta lambda hInd
    hUpperBrauer hPlusBrauer hLowerBrauer phiUpper hMstable hstable t0 u tSigma
    sigmaPlus sigmaMinus hSigmaPlus hSigmaMinus tField fieldLabelPlus fieldLabelMinus
    fieldB fieldPlus hSquarePlus hSquareMinus hFieldPlus hFieldMinus hchi hCoefficient
    hField hbeta hAct hCoeffLine hFieldLine hConjLine inverter hInverterMove hInverterLabel
    hRealLabel hnonabelian E0 hE0 hodd hM f horder n hn hpower hgen hA hH

end Original
set_option pp.maxSteps 20000 in
#check original_induced_source_realization
end Feit.E8RealOddOriginalInducedCallerR51
