import Feit.E7MixedOriginalFiniteLangR49
import Feit.E7MixedChosenCarrierMatchedR49
import Feit.E7MixedOriginalCanonicalModelR49
import Feit.E7MixedOriginalIndexR49

/-! Exact finite Lang carrier substitution into the already checked generic
chosen-phase consumer. This theorem fixes j before the SAME Lang witness
b and uses the literal finite coordinates throughout. It constructs no new
Q, upper representation, or common return: the native carrier consumer does
that once. Generic phase selection and Lang existence are joined separately. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped IsMulCommutative
namespace Feit.E7MixedOriginalFiniteMatchedR50
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalPrimeCoordinatesR49 E7MixedOriginalLangGeometryR49
open E7MixedOriginalFiniteLangR49 E7MixedQuotientCocycleR48 E7DiagonalPrimeLeviR44
open E7MixedOriginalClosureRootsR49 CentralCocycleExtension E7MixedUpperLinearizationR49
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14 CyclicNormExtensionReturns
variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]
  (iota : E7MixedOriginalPrimeLeviR49.Levi F →* X) (hiota : Function.Injective iota)
  (basis : Module.Basis (Fin 2) F E) (d : Eˣ)
  (sigma : X →* X) (r : ℕ) (hr : 0 < r)
  (hprime : ∀ x, sigma (iota x)=iota x)
local notation "LP" => E7MixedOriginalPrimeLeviR49.lower iota basis d
local instance primeCommutative : IsMulCommutative LP := by
  change IsMulCommutative (E7MixedOriginalPrimeLeviR49.embedding iota basis d).range
  infer_instance
local notation "hLP" => lower_fixed iota basis d sigma hprime
local notation "c0" => E7MixedOriginalPrimeLeviR49.c iota hiota basis d
variable (m j : ℕ) (b : X)
variable (hLang : b⁻¹ * sigma^[r] b =
  (((E7MixedOriginalPrimeLeviR49.c iota hiota basis d)^(m*j) :
    E7MixedOriginalPrimeLeviR49.lower iota basis d) : X)⁻¹)
local notation "I0" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "D" => LangCarrierGeometryR11.normal sigma r hr
local notation "L" => LangCarrierGeometryR11.lower sigma r hr LP hLP (c0^(m*j)) b hLang
local notation "e" => LangCarrierGeometryR11.lowerEquiv sigma r hr LP hLP (c0^(m*j)) b hLang
local notation "h" => LangCarrierGeometryR11.element sigma r hr LP hLP (c0^(m*j)) b hLang


variable [Finite (fixed sigma r)] [NeZero r]
  (C T0 : Subgroup X) [IsMulCommutative T0]
  (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (hC : iota.range ≤ C) (hb : b∈C)
  (hbase : Disjoint (E7MixedOriginalPrimeLeviR49.lower iota basis d) T0)
  (hstable : ∀ c : C, sigma (c : X)∈C)
  (theta : MulAut T0) (htheta : ∀ t : T0, (theta t : X)=sigma (t : X))
local notation "T" => E7DiagonalOriginalTorusActionR44.torus sigma r hr T0 hT
local notation "B" => (L ⊔ T : Subgroup I0)
local notation "H" => CyclicNormCarrier.carrier B h
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr


variable (horder : orderOf (automorphism sigma r hr)=r)
local notation "act" => E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder
local notation "IF" => ((fixed sigma r) ⋊[act] Cf r)
local instance : Finite IF :=
  Finite.of_equiv ((fixed sigma r) × Cf r) SemidirectProduct.equivProd.symm
local notation "ea" => E7MixedOriginalAmbientCoordinatesR49.ambientEquiv (automorphism sigma r hr) r horder

local notation "BF" => baseFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder
local notation "LF" => lowerFinite iota hiota basis d sigma r hr hprime m j b hLang horder
local notation "hF" => correctedFinite iota hiota basis d sigma r hr hprime m j b hLang horder
local notation "HF" => carrierFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder
local notation "cF" => cFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
local notation "uF" => uFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
local notation "dF" => deltaFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
local notation "coordF" => coordinatesFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
variable (eD : (fixed sigma r)⧸commutator (fixed sigma r) ≃* C2)
local notation "NF" => normalFinite sigma r hr horder eD
local notation "DF" => adjointFinite sigma r hr horder
local notation "model" => modelFinite sigma r hr horder eD

local notation "S0" => commutator (fixed sigma r)
local notation "hact" => (fun z : Cf r => derived_stable (act z))
local notation "hNF" => E7MixedOriginalQuotientModelR49.quotientMap_kernel S0 eD r act hact

include hcentral hC hb hbase hstable htheta in
theorem original_finite_matched
    [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)]
    (hgate : commutator (fixed sigma r)⊔(Subgroup.inclusion hT).range=⊤)
    (hnonabelian : ¬IsMulCommutative S)
    (p : ℕ) [CharP F p] (hp : p.Prime) (hres : p%12=5 ∨ p%12=7)
    (hdorder : orderOf d=E7MixedOriginalIndexR49.index p)
    (a : ℕ) (hj : j<2^a) (hf : 2∣r) (hfvalue : r=2^a*m)
    (delta : T0) (hdgen : ∀ t : T0, t∈Subgroup.zpowers delta)
    (hdeltaOrder : orderOf delta=p^r-1)
    (hdeltaFrob : sigma (delta : X)=(delta : X)^p)
    (rho : OrdinaryIrreducibleCharacter S0)
    (chi : OrdinaryIrreducibleCharacter (fixed sigma r))
    (hchi : ∀ n : S0, chi.character (n : fixed sigma r)=rho.character n)
    (phiS : MulAut S0)
    (Xupper : CharacterExtensions (CyclicAutomorphismAmbient.normal phiS)
      (CyclicAutomorphismAmbient.normalCharacter phiS (Irr.ofOrdinary rho)))
    (lambda : (fixed sigma r)⧸S0→*ℂˣ) (hlambda : lambda≠1)
    (hphi : ∀ n : S0, act (E7MixedUpperProjectiveR49.fieldGenerator r)
      (n : fixed sigma r)=(phiS n : fixed sigma r))
    (hperiodS : orderOf phiS∣r)
    (hexchange : ∀ x : fixed sigma r,
      chi.character (act (E7MixedUpperProjectiveR49.fieldGenerator r) x)=
        (lambda (QuotientGroup.mk' S0 x) : ℂ)*chi.character x)
    (hD : BrauerRealisationInput (fixed sigma r))
    (hA : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phiS))
    (hfaithful : Function.Injective (conjugationAction NF))
    (hK : cyclotomicField (E7MixedOriginalIndexR49.index p*p)≤cyclotomicClosure)
    (hchiK : (Irr.ofOrdinary chi).field≤cyclotomicField (E7MixedOriginalIndexR49.index p*p))
    (hparentK : (CyclicAutomorphismAmbient.normalCharacter phiS (Irr.ofOrdinary rho)).field≤
      cyclotomicField (E7MixedOriginalIndexR49.index p*p))
  (hreturn :
    letI : NeZero (E7MixedOriginalIndexR49.index p) :=
      ⟨Nat.ne_of_gt (E7MixedOriginalIndexR49.index_positive p hp.one_lt)⟩
    ∀ {H0 : Type} [Group H0],
    ∀ (cReturn uReturn dReturn hReturn : H0) (quotient : H0→*(CyclicAutomorphismAmbient.Ambient phiS)⧸CyclicAutomorphismAmbient.normal phiS),
      quotient cReturn=1 → quotient uReturn=1 → quotient dReturn=1 →
      quotient hReturn=QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phiS) (generatorElement phiS) →
      (∀ x : H0, ∃ r t v k : ℕ, x=(cReturn^r*uReturn^t*dReturn^v)*hReturn^k) →
    ∀ (zeta xi eta : cyclotomicClosureˣ), zeta^(E7MixedOriginalIndexR49.index p)=1 → xi^p=1 → eta^(E7MixedOriginalIndexR49.index p)=1 →
    ∀ Q : H0→cyclotomicClosureˣ,
      (∀ r t v k : ℕ, Q ((cReturn^r*uReturn^t*dReturn^v)*hReturn^k)=
        zeta^r*xi^t*eta^v*(root (E7MixedOriginalIndexR49.index p*2^a)^j)^k) →
    ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    ∀ x : H0, Units.map sigma.val.toMonoidHom (Q x)=Q x*
      LinearCharacterGalois.closure
        (returnLine (CyclicAutomorphismAmbient.normal phiS)
          (CyclicAutomorphismAmbient.normalCharacter phiS (Irr.ofOrdinary rho))
          Xupper (cyclotomicField (E7MixedOriginalIndexR49.index p*p)) hK hparentK hA sigma) (quotient x)) :
    let alpha := finiteCocycle NF r hf model
    Nonempty (CyclotomicMatchedPairData
      (CentralCocycleExtension.normal NF alpha)
      (CentralCocycleExtension.lower NF alpha HF)
      (CocycleCoverGeometryR2.normalCharacter NF alpha
        (E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter S0 r act NF hNF rho))
      (conjugationImage (CentralCocycleExtension.normal NF alpha))) ∧
    ((conjugationImage (CentralCocycleExtension.normal NF alpha)).map
      (MulAut.congr (CentralCocycleExtension.normalEquiv NF alpha).symm).toMonoidHom).map
        (MulAut.congr (E7MixedOriginalNormalCoordinatesR49.originalNormalEquiv S0 r act NF hNF).symm).toMonoidHom=
          E7MixedOriginalNormalCoordinatesR49.originalImage S0 r act NF hNF := by
  classical
  letI : Fintype (fixed sigma r) := Fintype.ofFinite _
  have hp1 : 1<p := hp.one_lt
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (E7MixedOriginalIndexR49.index p) :=
    ⟨Nat.ne_of_gt (E7MixedOriginalIndexR49.index_positive p hp.one_lt)⟩
  letI : NeZero (2*(p-1)) := ⟨Nat.ne_of_gt (by omega)⟩
  have hcov := E7MixedOriginalFiniteLangR49.original_cover_and_proper
    iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
    hstable theta htheta horder eD hgate hnonabelian
  have hcorrect := E7MixedOriginalFiniteLangR49.original_corrected_coordinates
    iota hiota basis d sigma r hr hprime m j b hLang C hb hstable horder eD
  have hdiag := E7MixedOriginalFiniteLangR49.original_diagonal_coordinates_of_gate
    iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
    horder eD delta hdgen hgate
  have hLS := E7MixedOriginalFiniteLangR49.original_lower_normal
    iota hiota basis d sigma r hr hprime m j b hLang C hC hb horder eD
  have hcL := cFinite_mem_lower iota hiota basis d sigma r hr hprime m j b hLang
    C T0 hT hcentral hC hb hbase horder
  have huL := uFinite_mem_lower iota hiota basis d sigma r hr hprime m j b hLang
    C T0 hT hcentral hC hb hbase horder
  have hcorder : orderOf (generator (normCorrected basis d))=E7MixedOriginalIndexR49.index p :=
    (E7DiagonalPrimeLeviR44.generator_order _).trans ((orderOf_injective (normCorrected basis)
      (normCorrected_injective basis) d).trans hdorder)
  have huorder : orderOf (generator (rootUnipotent (F:=F)))=p :=
    (E7DiagonalPrimeLeviR44.generator_order _).trans (rootUnipotent_order p)
  have hwords (x : BF) : ∃ v t w : ℕ, x=cF^v*uF^t*(dF delta)^w := by
    obtain ⟨v,t,w,he⟩ := E7MixedOriginalFiniteLangR49.original_base_words
      iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
      horder p hp.pos (by rw [hdorder];exact E7MixedOriginalIndexR49.index_positive p hp.one_lt)
      delta hdgen x
    exact ⟨v,t,w,Subtype.ext he⟩
  have hmodel : E7MixedOriginalQuotientModelR49.originalQuotientEquiv
      S0 eD r act hact NF hNF=model :=
    E7MixedOriginalCanonicalModelR49.original_canonical_model_eq S0 eD r act hact
  have hresult :=
    (E7MixedChosenCarrierMatchedR49.chosen_carrier_finite_cover_matched
      S0 eD rho chi hchi phiS Xupper lambda hlambda r hf act hact hphi hperiodS hexchange
      NF hNF hD hA p (E7MixedOriginalIndexR49.index p) a m ⟨j,hj⟩ hK hchiK hparentK hreturn
      DF BF hF
      (normalFinite_le_adjoint sigma r hr horder eD)
      (baseFinite_le_adjoint iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder eD)
      (E7MixedOriginalFiniteLangR49.original_normalizer iota hiota basis d sigma r hr hprime
        m j b hLang C T0 hT hcentral hC hb hbase hstable theta htheta horder)
      (E7MixedOriginalFiniteLangR49.original_period iota hiota basis d sigma r hr hprime
        m j b hLang horder) hcov.1 hcov.2 hfaithful
      (fun x => by
        rw [hmodel]
        exact original_base_field iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder eD x)
      (by simpa only [hmodel] using congrArg Prod.snd hcorrect)
      (by simpa only [hmodel] using congrArg Prod.fst hcorrect)
      ((LF).subgroupOf BF) cF uF (dF delta) hcL huL
      (fun l => E7MixedOriginalFiniteLangR49.original_lower_fixed
        iota hiota basis d sigma r hr hprime m j b hLang horder ⟨l.val.val,l.property⟩)
      (fun l => by
        rw [hmodel]
        exact congrArg Prod.fst (original_lower_coordinates
          iota hiota basis d sigma r hr hprime m j b hLang C hC hb horder eD ⟨l.val.val,l.property⟩))
      (by simpa only [hmodel] using congrArg Prod.fst hdiag)
      hp.one_lt hfvalue (E7MixedOriginalIndexR49.index_coprime p hp hres)
      (E7MixedOriginalFiniteLangR49.original_diagonal_action iota hiota basis d sigma r hr hprime
        m j b hLang C T0 hT hcentral hC hb hbase hstable theta htheta horder p delta hdeltaFrob)
      coordF (generator (normCorrected basis d)) (generator (rootUnipotent (F:=F))) delta
      (E7MixedOriginalFiniteLangR49.coordinates_c iota hiota basis d sigma r hr hprime
        m j b hLang C T0 hT hcentral hC hb hbase horder)
      (E7MixedOriginalFiniteLangR49.coordinates_u iota hiota basis d sigma r hr hprime
        m j b hLang C T0 hT hcentral hC hb hbase horder)
      (E7MixedOriginalFiniteLangR49.coordinates_delta iota hiota basis d sigma r hr hprime
        m j b hLang C T0 hT hcentral hC hb hbase horder delta)
      (generator_spans _) (generator_spans _) hdgen hcorder huorder
      (by
        rw [hdeltaOrder]
        exact E7MixedOriginalRootPeriodsR49.even_field_period p r
          (E7MixedOriginalIndexR49.odd_of_residue p hres) hf)
      (E7MixedOriginalIndexR49.eta_period_dvd p)
      (E7MixedOriginalFiniteLangR49.original_power iota hiota basis d sigma r hr hprime
        m j b hLang C T0 hT hcentral hC hb hbase horder)
      (hLS hcL) (hLS huL) hwords)
  dsimp only at hresult
  rw [hmodel] at hresult
  exact hresult

set_option pp.maxSteps 20000 in
#check original_finite_matched
end Feit.E7MixedOriginalFiniteMatchedR50
