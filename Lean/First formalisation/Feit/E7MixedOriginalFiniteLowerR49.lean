import Feit.E7MixedOriginalFiniteLangR49
import Feit.E7MixedOriginalCarrierLowerR49
import Feit.E7MixedOriginalIndexR49

/-! The original mixed lower package on the SAME finite Lang carrier.
The exponent j has already been chosen from the given X before the Lang
witness b. Every quotient coordinate and subgroup/period obligation comes
from the actual finite Lang transport; the checked carrier constructor
then constructs one Q, Y and normal line with the prescribed field. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped IsMulCommutative
namespace Feit.E7MixedOriginalFiniteLowerR49
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalPrimeCoordinatesR49 E7MixedOriginalLangGeometryR49
open E7MixedOriginalFiniteLangR49 E7MixedQuotientCocycleR48 E7DiagonalPrimeLeviR44
open E7MixedOriginalClosureRootsR49 CentralCocycleExtension E7MixedUpperLinearizationR49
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

include hcentral hC hb hbase hstable htheta in
theorem exists_original_finite_lower
    [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)]
    (hgate : commutator (fixed sigma r)⊔(Subgroup.inclusion hT).range=⊤)
    (hnonabelian : ¬IsMulCommutative S)
    (p : ℕ) [CharP F p] (hp : p.Prime) (hres : p%12=5 ∨ p%12=7)
    (hdorder : orderOf d=E7MixedOriginalIndexR49.index p)
    (a : ℕ) (hf : 2∣r) (hfvalue : r=2^a*m)
    (delta : T0) (hdgen : ∀ t : T0, t∈Subgroup.zpowers delta)
    (hdeltaOrder : orderOf delta=p^r-1)
    (hdeltaFrob : sigma (delta : X)=(delta : X)^p)
    (sign : C2→*cyclotomicClosureˣ) (hsign : sign signGenerator=-1) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero (E7MixedOriginalIndexR49.index p) :=
      ⟨Nat.ne_of_gt (E7MixedOriginalIndexR49.index_positive p hp.one_lt)⟩
    letI : NeZero (2*(p-1)) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hp.one_lt))⟩
    let H0 := HF
    let N := (NF).subgroupOf H0
    let lift := (Subgroup.subgroupOfEquivOfLe (CyclicNormCarrier.le_carrier BF hF)).symm
    let cover := (E7MixedOriginalFiniteLangR49.original_cover_and_proper
      iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
      hstable theta htheta horder eD hgate hnonabelian).1
    let lowerModel := E7MixedOriginalCommonModelR49.lowerModel NF H0 cover r model
    ∃ (Q : H0→cyclotomicClosureˣ)
      (Y : Extension N (finiteCocycle N r hf lowerModel)→*cyclotomicClosureˣ)
      (line : N→*ℂˣ),
      Q 1=1 ∧
      (∀ x y, Q x*Q y=sign (finiteCocycle N r hf lowerModel
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N y))*Q (x*y)) ∧
      (∀ v t w k : ℕ, Q (((lift cF).val^v*(lift uF).val^t*(lift (dF delta)).val^w)*
          (CyclicNormCarrier.generator BF hF)^k)=
        root (E7MixedOriginalIndexR49.index p)^v*root p^t*root (2*(p-1))^w*
          (root (E7MixedOriginalIndexR49.index p*2^a)^j)^k) ∧
      (∀ x, Y x=sign x.scalar*Q x.base) ∧
      (∀ n : N, (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ)) ∧
      characterField (fun n => (line n : ℂ))=
        cyclotomicField (E7MixedOriginalIndexR49.index p*p) := by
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
    (generator_order _).trans ((orderOf_injective (normCorrected basis)
      (normCorrected_injective basis) d).trans hdorder)
  have huorder : orderOf (generator (rootUnipotent (F:=F)))=p :=
    (generator_order _).trans (rootUnipotent_order p)
  have hwords (x : BF) : ∃ v t w : ℕ, x=cF^v*uF^t*(dF delta)^w := by
    obtain ⟨v,t,w,he⟩ := E7MixedOriginalFiniteLangR49.original_base_words
      iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
      horder p hp.pos (by rw [hdorder];exact E7MixedOriginalIndexR49.index_positive p hp.one_lt)
      delta hdgen x
    exact ⟨v,t,w,Subtype.ext he⟩
  exact E7MixedOriginalCarrierLowerR49.exists_original_carrier_lower
    NF DF BF hF
    (normalFinite_le_adjoint sigma r hr horder eD)
    (baseFinite_le_adjoint iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder eD)
    (E7MixedOriginalFiniteLangR49.original_normalizer iota hiota basis d sigma r hr hprime
      m j b hLang C T0 hT hcentral hC hb hbase hstable theta htheta horder)
    r hf (E7MixedOriginalFiniteLangR49.original_period iota hiota basis d sigma r hr hprime
      m j b hLang horder) model hcov.1
    (original_base_field iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder eD)
    (congrArg Prod.snd hcorrect) (congrArg Prod.fst hcorrect)
    ((LF).subgroupOf BF) cF uF (dF delta) hcL huL
    (fun l => E7MixedOriginalFiniteLangR49.original_lower_fixed
      iota hiota basis d sigma r hr hprime m j b hLang horder ⟨l.val.val,l.property⟩)
    (fun l => congrArg Prod.fst (original_lower_coordinates
      iota hiota basis d sigma r hr hprime m j b hLang C hC hb horder eD ⟨l.val.val,l.property⟩))
    (congrArg Prod.fst hdiag) p (E7MixedOriginalIndexR49.index p) a m j hp.one_lt hfvalue
    (E7MixedOriginalIndexR49.index_coprime p hp hres)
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
    (E7MixedOriginalIndexR49.eta_period_dvd p) sign hsign
    (E7MixedOriginalFiniteLangR49.original_power iota hiota basis d sigma r hr hprime
      m j b hLang C T0 hT hcentral hC hb hbase horder)
    (hLS hcL) (hLS huL) hwords

set_option pp.maxSteps 20000 in
#check exists_original_finite_lower
end Feit.E7MixedOriginalFiniteLowerR49
