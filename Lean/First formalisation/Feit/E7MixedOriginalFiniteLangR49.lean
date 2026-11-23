import Feit.E7MixedOriginalLangCarrierR49
import Feit.E7MixedOriginalDerivedCosetR49
import Feit.E7MixedOriginalBaseCoordinatesR49
import Feit.E7MixedOriginalAmbientCoordinatesR49
import Feit.E7MixedOriginalQuotientModelR49

/-! Pull back the SAME Lang base and corrected generator along the canonical
positive cyclic ambient equivalence. There is one quotient model, on D semidirect
C_f; the same product coordinates and c/u/delta are transported to it. No second
lower carrier, Q, line, field, or model-matching outcome is selected. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped IsMulCommutative
namespace Feit.E7MixedOriginalFiniteLangR49
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalPrimeCoordinatesR49 E7MixedOriginalLangGeometryR49
open E7MixedOriginalLangCarrierR49 E7MixedOriginalBaseCoordinatesR49
open E7MixedQuotientCocycleR48 E7DiagonalPrimeLeviR44

private def pullEquiv {A G : Type*} [Group A] [Group G] (e : A ≃* G) (U : Subgroup G) :
    U.comap e.toMonoidHom ≃* U :=
  (MulEquiv.subgroupCongr (Subgroup.comap_equiv_eq_map_symm' e U)).trans
    (e.symm.subgroupMap U).symm

private theorem pullEquiv_symm_value {A G : Type*} [Group A] [Group G]
    (e : A ≃* G) (U : Subgroup G) (u : U) :
    ((pullEquiv e U).symm u : A)=e.symm u := rfl

private theorem pullEquiv_value {A G : Type*} [Group A] [Group G]
    (e : A ≃* G) (U : Subgroup G) (u : U.comap e.toMonoidHom) :
    (pullEquiv e U u : G)=e u := rfl

theorem derived_stable {D : Type*} [Group D] (a : MulAut D) :
    (commutator D).map a.toMonoidHom=commutator D :=
  Subgroup.characteristic_iff_map_eq.mp (inferInstance : (commutator D).Characteristic) a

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


variable [Finite (fixed sigma r)]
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
local notation "ea" => E7MixedOriginalAmbientCoordinatesR49.ambientEquiv (automorphism sigma r hr) r horder

abbrev baseFinite : Subgroup IF := (B).comap (ea).toMonoidHom
abbrev lowerFinite : Subgroup IF := (L).comap (ea).toMonoidHom
def correctedFinite : IF := (ea).symm h
abbrev carrierFinite : Subgroup IF := CyclicNormCarrier.carrier
  (baseFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder)
  (correctedFinite iota hiota basis d sigma r hr hprime m j b hLang horder)
def baseEquiv : baseFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder ≃* B :=
  pullEquiv ea B
local notation "BF" => baseFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder
local notation "LF" => lowerFinite iota hiota basis d sigma r hr hprime m j b hLang horder
local notation "hF" => correctedFinite iota hiota basis d sigma r hr hprime m j b hLang horder
local notation "eB" => baseEquiv iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder
local notation "coord0" => E7MixedOriginalBaseCoordinatesR49.coordinates
  iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
local notation "cB0" => E7MixedOriginalBaseCoordinatesR49.baseC
  iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
local notation "uB0" => E7MixedOriginalBaseCoordinatesR49.baseU
  iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
local notation "dB0" => E7MixedOriginalBaseCoordinatesR49.baseDelta
  iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase

def coordinatesFinite : BF ≃* Subgroup.zpowers (normCorrected basis d) ×
    (Subgroup.zpowers (rootUnipotent (F:=F)) × T0) := (eB).trans coord0

def cFinite : BF := (eB).symm cB0
def uFinite : BF := (eB).symm uB0
def deltaFinite (delta : T0) : BF := (eB).symm (dB0 delta)
local notation "cF" => cFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
local notation "uF" => uFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
local notation "dF" => deltaFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder
local notation "coordF" => coordinatesFinite iota hiota basis d sigma r hr hprime m j b hLang
  C T0 hT hcentral hC hb hbase horder

theorem coordinates_c : coordF cF=(generator (normCorrected basis d),1,1) := by
  change coord0 ((eB) ((eB).symm cB0))=_
  rw [MulEquiv.apply_symm_apply]
  exact E7MixedOriginalBaseCoordinatesR49.coordinates_c iota hiota basis d sigma r hr hprime
    m j b hLang C T0 hT hcentral hC hb hbase

theorem coordinates_u : coordF uF=(1,generator (rootUnipotent (F:=F)),1) := by
  change coord0 ((eB) ((eB).symm uB0))=_
  rw [MulEquiv.apply_symm_apply]
  exact E7MixedOriginalBaseCoordinatesR49.coordinates_u iota hiota basis d sigma r hr hprime
    m j b hLang C T0 hT hcentral hC hb hbase

theorem coordinates_delta (delta : T0) : coordF (dF delta)=(1,1,delta) := by
  change coord0 ((eB) ((eB).symm (dB0 delta)))=_
  rw [MulEquiv.apply_symm_apply]
  exact E7MixedOriginalBaseCoordinatesR49.coordinates_delta iota hiota basis d sigma r hr hprime
    m j b hLang C T0 hT hcentral hC hb hbase delta

theorem cFinite_value : (cF : IF)=(ea).symm (e c0) := by
  rw [cFinite,baseEquiv,pullEquiv_symm_value,E7MixedOriginalBaseCoordinatesR49.baseC_value]

theorem uFinite_value : (uF : IF)=(ea).symm
    (e (E7MixedOriginalPrimeLeviR49.u iota hiota basis d)) := by
  rw [uFinite,baseEquiv,pullEquiv_symm_value,E7MixedOriginalBaseCoordinatesR49.baseU_value]

theorem deltaFinite_value (delta : T0) : (dF delta : IF)=(ea).symm
    (E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT delta) := by
  rw [deltaFinite,baseEquiv,pullEquiv_symm_value,E7MixedOriginalBaseCoordinatesR49.baseDelta_value]

include hcentral hC hb hbase hstable htheta in
theorem original_normalizer : hF∈Subgroup.normalizer (BF : Set IF) := by
  apply Subgroup.le_normalizer_comap (ea).toMonoidHom
  change (ea) ((ea).symm h)∈Subgroup.normalizer (B : Set I0)
  rw [MulEquiv.apply_symm_apply]
  exact E7MixedOriginalLangCarrierR49.original_normalizer iota hiota basis d sigma r hr hprime
    m j b hLang C T0 hT hcentral hC hb hbase hstable theta htheta

include hcentral hC hb hbase in
theorem original_power : hF^r=(cF : IF)^(m*j) := by
  apply (ea).injective
  simp only [map_pow,cFinite_value,correctedFinite,MulEquiv.apply_symm_apply]
  change (h)^r=(e c0 : I0)^(m*j)
  exact E7MixedOriginalLangGeometryR49.original_power iota hiota basis d sigma r hr hprime m j b hLang

theorem cFinite_mem_lower : (cF : IF)∈LF := by
  change (ea) (cF : IF)∈L
  rw [cFinite_value,MulEquiv.apply_symm_apply]
  exact (e c0).property

theorem uFinite_mem_lower : (uF : IF)∈LF := by
  change (ea) (uF : IF)∈L
  rw [uFinite_value,MulEquiv.apply_symm_apply]
  exact (e (E7MixedOriginalPrimeLeviR49.u iota hiota basis d)).property

theorem original_lower_fixed (l : LF) : hF*(l : IF)*hF⁻¹=l := by
  apply (ea).injective
  simp only [map_mul,map_inv,correctedFinite,MulEquiv.apply_symm_apply]
  change h*(ea (l : IF))*h⁻¹=ea (l : IF)
  exact E7MixedOriginalLangGeometryR49.original_lower_fixed iota hiota basis d sigma r hr hprime
    m j b hLang ⟨ea (l : IF),l.property⟩

include hcentral hC hb hbase hstable htheta in
theorem original_diagonal_action (p : ℕ) (delta : T0)
    (hdelta : sigma (delta : X)=(delta : X)^p) :
    hF*(dF delta : IF)*hF⁻¹=(dF delta : IF)^p := by
  apply (ea).injective
  simp only [map_mul,map_inv,map_pow,deltaFinite_value,correctedFinite,MulEquiv.apply_symm_apply]
  change h*E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT delta*h⁻¹=
    (E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT delta)^p
  exact E7MixedOriginalLangGeometryR49.original_diagonal_action iota hiota basis d sigma r hr hprime
    m j b hLang C T0 hT hcentral hb hstable theta htheta p delta hdelta

theorem carrierFinite_transport :
    carrierFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder=
      (H).comap (ea).toMonoidHom := by
  have hz : Subgroup.zpowers hF=(Subgroup.zpowers h).comap (ea).toMonoidHom := by
    rw [Subgroup.comap_equiv_eq_map_symm',MonoidHom.map_zpowers]
    rfl
  change BF⊔Subgroup.zpowers hF=(B⊔Subgroup.zpowers h).comap (ea).toMonoidHom
  rw [hz,Subgroup.comap_sup_eq (ea).toMonoidHom _ _ (ea).surjective]

variable (eD : (fixed sigma r)⧸commutator (fixed sigma r) ≃* C2)
local notation "hact" => (fun z : Cf r => derived_stable (act z))
abbrev normalFinite : Subgroup IF :=
  E7MixedOriginalQuotientModelR49.normal (commutator (fixed sigma r)) eD r act hact
def modelFinite : IF⧸normalFinite sigma r hr horder eD ≃* C2 × Cf r :=
  E7MixedOriginalQuotientModelR49.quotientEquiv (commutator (fixed sigma r)) eD r act hact
local notation "NF" => normalFinite sigma r hr horder eD
local notation "model" => modelFinite sigma r hr horder eD

theorem normalFinite_transport : NF=(S).comap (ea).toMonoidHom := by
  change (E7MixedOriginalQuotientModelR49.quotientMap (commutator (fixed sigma r)) eD r act hact).ker=_
  rw [E7MixedOriginalQuotientModelR49.quotientMap_kernel]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ea (SemidirectProduct.inl y)∈S
    rw [E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_inl]
    exact ⟨y,hy,rfl⟩
  · intro hx
    change ea x∈S at hx
    obtain ⟨y,hy,he⟩ := hx
    refine ⟨y,hy,(ea).injective ?_⟩
    rw [E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_inl]
    exact he

@[simp] theorem modelFinite_mk (x : IF) :
    model (QuotientGroup.mk' NF x)=(eD (QuotientGroup.mk' (commutator (fixed sigma r)) x.left),x.right) := rfl

include hb hstable in
theorem original_corrected_coordinates [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)] :
    model (QuotientGroup.mk' NF hF)=(1,Multiplicative.ofAdd (1 : ZMod r)) := by
  have hx := E7MixedOriginalAmbientCoordinatesR49.original_corrected_element_coordinates
    (automorphism sigma r hr) r horder h rfl
  have hl := E7MixedOriginalDerivedCosetR49.original_left_mem_derived iota hiota basis d sigma r hr hprime
    m j b hLang C hb hstable
  rw [modelFinite_mk]
  apply Prod.ext
  · change eD (QuotientGroup.mk' (commutator (fixed sigma r)) ((ea).symm h).left)=1
    rw [hx.1]
    have he : QuotientGroup.mk' (commutator (fixed sigma r)) (h).left=1 :=
      (QuotientGroup.eq_one_iff _).mpr hl
    rw [he,map_one]
  · exact hx.2

theorem original_base_field (x : BF) : (model (QuotientGroup.mk' NF x.val)).2=1 := by
  rw [modelFinite_mk]
  have hx : (ea x.val).right=1 :=
    E7MixedOriginalLangCarrierR49.original_base_le_normal iota hiota basis d sigma r hr hprime
      m j b hLang T0 hT x.property
  change E7MixedOriginalAmbientCoordinatesR49.cyclicEquiv (automorphism sigma r hr) r horder x.val.right=1 at hx
  exact (E7MixedOriginalAmbientCoordinatesR49.cyclicEquiv (automorphism sigma r hr) r horder).injective
    (hx.trans (map_one _).symm)

include hC hb in
theorem original_lower_normal [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)] : LF≤NF := by
  intro x hx
  rw [normalFinite_transport]
  exact E7MixedOriginalLangCarrierR49.original_lower_derived iota hiota basis d sigma r hr hprime
    m j b hLang C hC hb hx

include hC hb in
theorem original_lower_coordinates [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)] (x : LF) :
    model (QuotientGroup.mk' NF x.val)=1 := by
  have he : QuotientGroup.mk' NF x.val=1 := (QuotientGroup.eq_one_iff _).mpr
    (original_lower_normal iota hiota basis d sigma r hr hprime m j b hLang C hC hb horder eD x.property)
  rw [he,map_one]

include eD in
theorem original_diagonal_outside (delta : T0)
    (hdelta : ∀ t : T0, t∈Subgroup.zpowers delta)
    (hgate : commutator (fixed sigma r)⊔(Subgroup.inclusion hT).range=⊤) :
    Subgroup.inclusion hT delta ∉ commutator (fixed sigma r) := by
  intro hd
  have hTderived : (Subgroup.inclusion hT).range≤commutator (fixed sigma r) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hdelta t)
    rw [←hk,map_zpow]
    exact (commutator (fixed sigma r)).zpow_mem hd k
  have htop : commutator (fixed sigma r)=⊤ := by
    rw [sup_of_le_left hTderived] at hgate
    exact hgate
  have htwo := E7MixedOriginalQuotientModelR49.original_index_two (commutator (fixed sigma r)) eD
  have hone : Nat.card ((fixed sigma r)⧸commutator (fixed sigma r))=1 := by
    rw [htop]
    exact Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top,⟨1⟩⟩
  omega

theorem original_diagonal_coordinates (delta : T0)
    (hdelta : Subgroup.inclusion hT delta ∉ commutator (fixed sigma r)) :
    model (QuotientGroup.mk' NF (dF delta : IF))=(Multiplicative.ofAdd (1 : ZMod 2),1) := by
  have hd : (dF delta : IF)=SemidirectProduct.inl (Subgroup.inclusion hT delta) := by
    rw [deltaFinite_value]
    apply (ea).injective
    rw [MulEquiv.apply_symm_apply,E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_inl]
    rfl
  rw [hd,modelFinite_mk]
  exact Prod.ext (E7MixedOriginalQuotientModelR49.original_diagonal_value
    (commutator (fixed sigma r)) eD (Subgroup.inclusion hT delta) hdelta) rfl

theorem original_diagonal_coordinates_of_gate (delta : T0)
    (hdelta : ∀ t : T0, t∈Subgroup.zpowers delta)
    (hgate : commutator (fixed sigma r)⊔(Subgroup.inclusion hT).range=⊤) :
    model (QuotientGroup.mk' NF (dF delta : IF))=(Multiplicative.ofAdd (1 : ZMod 2),1) :=
  original_diagonal_coordinates iota hiota basis d sigma r hr hprime m j b hLang
    C T0 hT hcentral hC hb hbase horder eD delta
      (original_diagonal_outside sigma r T0 hT eD delta hdelta hgate)

abbrev adjointFinite : Subgroup IF := (SemidirectProduct.rightHom : IF→*Cf r).ker

include eD in
theorem baseFinite_le_adjoint : BF≤adjointFinite sigma r hr horder := by
  intro x hx
  have hh := original_base_field iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder eD ⟨x,hx⟩
  exact hh

theorem normalFinite_le_adjoint : NF≤adjointFinite sigma r hr horder := by
  intro x hx
  change (eD (QuotientGroup.mk' (commutator (fixed sigma r)) x.left),x.right)=(1,1) at hx
  exact congrArg Prod.snd hx

theorem original_period : CyclicNormCarrier.period (adjointFinite sigma r hr horder) hF=r := by
  let qE := QuotientGroup.quotientKerEquivOfSurjective
    (SemidirectProduct.rightHom : IF→*Cf r) SemidirectProduct.rightHom_surjective
  change orderOf (QuotientGroup.mk' (adjointFinite sigma r hr horder) hF)=r
  rw [←orderOf_injective qE.toMonoidHom qE.injective]
  change orderOf (((ea).symm h).right)=r
  rw [(E7MixedOriginalAmbientCoordinatesR49.original_corrected_element_coordinates
    (automorphism sigma r hr) r horder h rfl).2]
  exact (orderOf_ofAdd_eq_addOrderOf (1 : ZMod r)).trans (ZMod.addOrderOf_one r)

theorem original_base_words (p : ℕ) [CharP F p] (hp : 0<p) (hdorder : 0<orderOf d)
    (delta : T0) (hdelta : ∀ t : T0, t∈Subgroup.zpowers delta) (x : BF) :
    ∃ a v w : ℕ, x.val=((cF : IF)^a*(uF : IF)^v)*(dF delta : IF)^w := by
  obtain ⟨a,v,w,he⟩ := E7MixedOriginalBaseCoordinatesR49.original_base_words
    iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
    p hp hdorder delta hdelta (eB x)
  have hx : x=cF^a*uF^v*(dF delta)^w := by
    apply (eB).injective
    simpa only [map_mul,map_pow,cFinite,uFinite,deltaFinite,MulEquiv.apply_symm_apply] using he
  exact ⟨a,v,w,congrArg (fun y : BF => (y : IF)) hx⟩

include hcentral hC hb hbase hstable htheta in
theorem original_cover_and_proper [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)]
    (hgate : commutator (fixed sigma r)⊔(Subgroup.inclusion hT).range=⊤)
    (hnonabelian : ¬IsMulCommutative S) :
    NF⊔carrierFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder=⊤ ∧
      NF⊓carrierFinite iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder<NF := by
  have hh := E7MixedOriginalLangCarrierR49.original_cover_and_proper iota hiota basis d sigma r hr hprime
    m j b hLang C T0 hT hcentral hC hb hbase hstable theta htheta horder hgate hnonabelian
  rw [normalFinite_transport,carrierFinite_transport]
  constructor
  · rw [Subgroup.comap_sup_eq (ea).toMonoidHom _ _ (ea).surjective,hh.1,Subgroup.comap_top]
  · have hp := (Subgroup.comap_lt_comap_of_surjective (f:=(ea).toMonoidHom) (ea).surjective).mpr hh.2
    simpa only [Subgroup.comap_inf] using hp

set_option pp.maxSteps 20000 in
#check coordinatesFinite
set_option pp.maxSteps 20000 in
#check original_corrected_coordinates
set_option pp.maxSteps 20000 in
#check original_base_field
set_option pp.maxSteps 20000 in
#check original_lower_coordinates
set_option pp.maxSteps 20000 in
#check original_diagonal_coordinates
set_option pp.maxSteps 20000 in
#check original_diagonal_coordinates_of_gate
set_option pp.maxSteps 20000 in
#check original_cover_and_proper
set_option pp.maxSteps 20000 in
#check original_period
set_option pp.maxSteps 20000 in
#check original_base_words
end Feit.E7MixedOriginalFiniteLangR49
