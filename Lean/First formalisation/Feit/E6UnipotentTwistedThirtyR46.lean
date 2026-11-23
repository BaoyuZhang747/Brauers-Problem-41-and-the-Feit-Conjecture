import Feit.E6UnipotentTwistedHCOriginalR46

/-! Literal original twisted E6 unipotent family closure. RawCase has only
constructors carrying the exact published geometric/HC/local source data;
there is no constructor accepting an extension, return or matched result.
The two native HC callers supply the mathematical conclusion. The thirty
labels and their original occurrence/exhaustion dictionary are the precise
GM Table4.12 classification input; the count and union are then derived.
This source packaging itself receives no independent proof-work credit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentTwistedThirtyR46
open NumberField IsDedekindDomain Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open E6UnipotentTwistedOriginalDataR46 E6UnipotentTwistedHCOriginalR46

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

inductive RawCase (K : IntermediateField ℚ ℂ) :
    (N : Type) → [Group N] → OrdinaryIrreducibleCharacter N → Prop where
  | toral
      {A W Q Index : Type} [groupA : Group A]
        (D : CosetMinimumSource W Q)
        (F sigma gamma : A →* A) (f : ℕ)
        (hF : ∀ x, F x = gamma (sigma^[f] x))
        (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
        (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
        (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
        [finiteFixed : Fintype (SkewFixedPoints.fixedSubgroup F)]
        (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
        (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
        (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
          (p : SkewFixedPoints.fixedSubgroup F) = l * u)
        [normalUP : (U.subgroupOf P).Normal]
        (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
        (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
        (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
        (dimension : Index → ℕ)
        (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
        (I BIdx : Index → Type*) (relativeCoset : ∀ k, I k → Q)
        (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
        (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
          P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
        (k : Index)
      
      [dimK : FiniteDimensional ℚ K]
        (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
        (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchiK : chi.field ≤ K) (hLambdaK : (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)).field ≤ K)
        (hinv : ∀ s, chi ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) s) = chi s)
        (horder : orderOf (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) = 2 * f)
        (p : ℕ) (hp : p.Prime)
        (alpha : cyclotomicClosureˣ)
        (models : Models (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha)
        (hAmbient : BrauerRealisationInput (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
        (hHL : BrauerRealisationInput (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))
      
          (O : OriginalData (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) chi f K alpha)
          (hlambda : ∀ l : L, (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) l = 1)
          (halphaOne : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = 1)
          (hocc : Feit.characterInnerProduct
            (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor (rho k))).character (chi : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0)
      : RawCase K O.N O.chiN
  | nontoral
      {A W Q Index : Type} [groupA : Group A]
        (D : CosetMinimumSource W Q)
        (F sigma gamma : A →* A) (f : ℕ)
        (hF : ∀ x, F x = gamma (sigma^[f] x))
        (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
        (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
        (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
        [finiteFixed : Fintype (SkewFixedPoints.fixedSubgroup F)]
        (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
        (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
        (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
          (p : SkewFixedPoints.fixedSubgroup F) = l * u)
        [normalUP : (U.subgroupOf P).Normal]
        (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
        (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
        (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
        (dimension : Index → ℕ)
        (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
        (I BIdx : Index → Type*) (relativeCoset : ∀ k, I k → Q)
        (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
        (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
          P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
        (k : Index)
      
      [dimK : FiniteDimensional ℚ K]
        (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
        (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchiK : chi.field ≤ K) (hLambdaK : (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)).field ≤ K)
        (hinv : ∀ s, chi ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) s) = chi s)
        (horder : orderOf (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) = 2 * f)
        (p : ℕ) (hp : p.Prime)
        {H : Type*} [groupH : Group H] [finiteH : Finite H] (pi : L →* H) (psi : MulAut H) (thetaH : Irr H)
        (hquot : OriginalAdjointQuotientInputR29.Input (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH)
        (b q0 : Kˣ) (xi sqrtP : K) (m : ℤ)
        (hsqrt : sqrtP ^ 2 = (p : K))
        (hb : (b : K) = xi * ((p : K) ^ f) ^ m)
        (hq : (q0 : K) = (p : K) ^ (2 * f))
        (alpha : cyclotomicClosureˣ)
        (halpha : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = (xi : ℂ))
        (models : Models (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha)
        (hAmbient : BrauerRealisationInput (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
        (hHL : BrauerRealisationInput (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))
        (hNL : BrauerRealisationInput (Subgroup.subgroupOf (lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L) (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))
        (hQL : letI := lowerNormal (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 hL (Subgroup.one_mem _)
          BrauerRealisationInput ((carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1) ⧸ (Subgroup.subgroupOf (lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L) (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))))
      
          (O : OriginalData (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) chi f K alpha)
          (hocc : Feit.characterInnerProduct
            (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor (rho k))).character (chi : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0)
          (family : ∀ v : Places (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha,
            ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
            CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (baseField (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha)) H psi (2 * f)
              (Units.map (localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha v).toMonoidHom b) (Units.map (localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha v).toMonoidHom q0) (OriginalAdjointLocalValuesR29.localValues (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH hquot K hLambdaK (localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha v)))
          (hcompare : ∀ (v : Places (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha),
            ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
            ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
            (∀ x : coefficientField (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha, j (IntermediateField.inclusion
              (finiteAmbient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha).toAmbient.field_le_closure x) =
                (models v).coefficientEmbedding x) →
            CyclotomicVirtualTraceComparisonInputR29.Input (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1) (models v).closure j)
      : RawCase K O.N O.chiN

/-- Every raw original source case produces its own prescribed covering character. -/
theorem RawCase.matched {K : IntermediateField ℚ ℂ} {N : Type} [Group N]
    {chiN : OrdinaryIrreducibleCharacter N} (h : RawCase K N chiN) :
    ∃ T : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  cases h with
  | @toral A W Q Index groupA D F sigma gamma f hF hcomm hbij lift hprime hgraph finiteFixed P L U hLP hUP hdis hfactor normalUP hP hL hU dimension rho I BIdx relativeCoset hfixed source k dimK hK hI chi hchiK hLambdaK hinv horder p hp alpha models hAmbient hHL O hlambda halphaOne hocc =>
    exact original_toral_matched
      (D := D) (F := F) (sigma := sigma) (gamma := gamma) (f := f)
      (hF := hF) (hcomm := hcomm) (hbij := hbij) (lift := lift)
      (hprime := hprime) (hgraph := hgraph) (P := P) (L := L) (U := U)
      (hLP := hLP) (hUP := hUP) (hdis := hdis) (hfactor := hfactor)
      (hP := hP) (hL := hL) (hU := hU) (dimension := dimension) (rho := rho)
      (I := I) (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed)
      (source := source) (k := k) (K := K) (hK := hK) (hI := hI) (chi := chi)
      (hchiK := hchiK) (hLambdaK := hLambdaK) (hinv := hinv)
      (horder := horder) (p := p) (hp := hp) (alpha := alpha)
      (models := models) (hAmbient := hAmbient) (hHL := hHL)
      O hlambda halphaOne hocc
  | @nontoral A W Q Index groupA D F sigma gamma f hF hcomm hbij lift hprime hgraph finiteFixed P L U hLP hUP hdis hfactor normalUP hP hL hU dimension rho I BIdx relativeCoset hfixed source k dimK hK hI chi hchiK hLambdaK hinv horder p hp H groupH finiteH pi psi thetaH hquot b q0 xi sqrtP m hsqrt hb hq alpha halpha models hAmbient hHL hNL hQL O hocc family hcompare =>
    exact original_nontoral_matched
      (D := D) (F := F) (sigma := sigma) (gamma := gamma) (f := f)
      (hF := hF) (hcomm := hcomm) (hbij := hbij) (lift := lift)
      (hprime := hprime) (hgraph := hgraph) (P := P) (L := L) (U := U)
      (hLP := hLP) (hUP := hUP) (hdis := hdis) (hfactor := hfactor)
      (hP := hP) (hL := hL) (hU := hU) (dimension := dimension) (rho := rho)
      (I := I) (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed)
      (source := source) (k := k) (K := K) (hK := hK) (hI := hI) (chi := chi)
      (hchiK := hchiK) (hLambdaK := hLambdaK) (hinv := hinv)
      (horder := horder) (p := p) (hp := hp) (alpha := alpha)
      (models := models) (hAmbient := hAmbient) (hHL := hHL)
      (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
      (b := b) (q0 := q0) (xi := xi) (sqrtP := sqrtP) (m := m)
      (hsqrt := hsqrt) (hb := hb) (hq := hq) (halpha := halpha)
      (hNL := hNL) (hQL := hQL) O hocc family hcompare

abbrev Label := Fin 25 ⊕ (Fin 2 ⊕ Fin 3)

theorem label_card : Nat.card Label = 30 := by
  simp only [Label, Nat.card_sum, Nat.card_fin]

/-- All thirty ACTUAL original characters, with the same exact lower field.
The source classification names those characters; it does not assume their
matched constructions. -/
theorem original_twisted_thirty {N : Type} [Group N]
    (K : IntermediateField ℚ ℂ) (series : Set (Irr N))
    (chi : Label → Irr N) (hMember : ∀ l, chi l ∈ series)
    (hDistinct : Function.Injective chi)
    (hExhaust : ∀ x ∈ series, ∃ l, chi l = x)
    (source : ∀ l, RawCase K N (chi l).realization) :
    Nat.card series = 30 ∧ ∀ x ∈ series,
      ∃ T : CyclotomicMatchedPairRealization N x.realization x.realization.automorphismStabilizer,
        T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  let e : Label ≃ series := Equiv.ofBijective (fun l => ⟨chi l,hMember l⟩) (by
    constructor
    · intro l m he
      exact hDistinct (congrArg Subtype.val he)
    · rintro ⟨x,hx⟩
      obtain ⟨l,hl⟩ := hExhaust x hx
      exact ⟨l,Subtype.ext hl⟩)
  refine ⟨(Nat.card_congr e.symm).trans label_card,?_⟩
  intro x hx
  obtain ⟨l,rfl⟩ := hExhaust x hx
  exact (source l).matched

end Feit.E6UnipotentTwistedThirtyR46
