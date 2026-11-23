import Feit.E7MixedOriginalLangGeometryR49
import Feit.FixedCoverCarrierLineR36

/-! Coordinates on the SAME mixed base B=L*T_delta. The original two-factor
prime Levi, its fixed Lang transport and the actual torus equivalence are
composed with the retained multiplication equivalence. The cyclic factors
and positive torus generator are preserved. No original product dictionary,
character, field, extension or matched pair is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalBaseCoordinatesR49
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalLangGeometryR49 E7DiagonalPrimeLeviR44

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
local notation "u0" => E7MixedOriginalPrimeLeviR49.u iota hiota basis d
variable (m j : ℕ) (b : X)
variable (hLang : b⁻¹ * sigma^[r] b =
  (((E7MixedOriginalPrimeLeviR49.c iota hiota basis d)^(m*j) :
    E7MixedOriginalPrimeLeviR49.lower iota basis d) : X)⁻¹)
local notation "I" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "L" => LangCarrierGeometryR11.lower sigma r hr LP hLP (c0^(m*j)) b hLang
local notation "eL" => LangCarrierGeometryR11.lowerEquiv sigma r hr LP hLP (c0^(m*j)) b hLang
local notation "eP" => E7MixedOriginalPrimeLeviR49.lowerEquiv iota hiota basis d
local notation "Cyc" => Subgroup.zpowers (normCorrected basis d)
local notation "Unip" => Subgroup.zpowers (rootUnipotent (F:=F))
variable (C T0 : Subgroup X) (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (hC : iota.range ≤ C) (hb : b∈C)
  (hbase : Disjoint (E7MixedOriginalPrimeLeviR49.lower iota basis d) T0)
local notation "T" => E7DiagonalOriginalTorusActionR44.torus sigma r hr T0 hT
local notation "eT" => E7DiagonalOriginalTorusActionR44.torusEquiv sigma r hr T0 hT
local notation "B" => (L ⊔ T : Subgroup I)
local notation "hc" => original_lower_torus_commute iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb
local notation "hd" => original_lower_torus_disjoint iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hb hbase

/-- Literal multiplication coordinates, with the original cyclic factors. -/
def coordinates : B ≃* Cyc × (Unip × T0) :=
  ((FixedCoverCarrierLineR36.productEquiv L T hc hd).symm.trans
    (((eL).symm.trans (eP).symm).prodCongr (eT).symm)).trans
      (MulEquiv.prodAssoc : (Cyc × Unip) × T0 ≃* Cyc × (Unip × T0))
local notation "coord" => coordinates iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase

/-- The inverse is exactly the original Lang-conjugated lower element times
its original torus element. This also pins all generator orientations. -/
theorem inverse_coordinates_value (x : Cyc) (y : Unip) (t : T0) :
    ((coord).symm (x,y,t) : I) = ((eL) ((eP) (x,y)) : I) *
      E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT t := rfl

def baseC : B := (coord).symm (generator (normCorrected basis d),1,1)
def baseU : B := (coord).symm (1,generator (rootUnipotent (F:=F)),1)
def baseDelta (delta : T0) : B := (coord).symm (1,1,delta)
local notation "cB" => baseC iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
local notation "uB" => baseU iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase
local notation "dB" => baseDelta iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb hbase

theorem coordinates_c : coord cB=(generator (normCorrected basis d),1,1) :=
  (coord).apply_symm_apply _
theorem coordinates_u : coord uB=(1,generator (rootUnipotent (F:=F)),1) :=
  (coord).apply_symm_apply _
theorem coordinates_delta (delta : T0) : coord (dB delta)=(1,1,delta) :=
  (coord).apply_symm_apply _

theorem baseC_value : (cB : I)=(eL) c0 := by
  rw [baseC,inverse_coordinates_value,map_one,mul_one]
  rfl
theorem baseU_value : (uB : I)=(eL) u0 := by
  rw [baseU,inverse_coordinates_value,map_one,mul_one]
  rfl
theorem baseDelta_value (delta : T0) :
    (dB delta : I)=E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT delta := by
  rw [baseDelta,inverse_coordinates_value]
  have he : (eP) ((1 : Cyc),(1 : Unip))=1 := (eP).map_one
  rw [he,map_one,OneMemClass.coe_one,one_mul]

private theorem finite_cyclic_power {A : Type*} [Group A] (g x : A)
    (hfinite : IsOfFinOrder g) (hx : x∈Subgroup.zpowers g) : ∃ k : ℕ, g^k=x :=
  (Submonoid.mem_powers_iff x g).mp (hfinite.mem_powers_iff_mem_zpowers.mpr hx)

/-- Natural monomial words on the actual B, for the original lower line and
normal-generation calculations. The torus source supplies its positive
cyclic generator; all product and Lang coordinates above are constructed. -/
theorem original_base_words [Finite (fixed sigma r)]
    (p : ℕ) [CharP F p] (hp : 0<p) (hdorder : 0<orderOf d)
    (delta : T0) (hdelta : ∀ t : T0, t∈Subgroup.zpowers delta)
    (x : B) : ∃ a v w : ℕ, x=cB^a*uB^v*(dB delta)^w := by
  letI : Finite T0 := Finite.of_injective (Subgroup.inclusion hT)
    (Subgroup.inclusion_injective hT)
  have hcorder : orderOf (generator (normCorrected basis d))=orderOf d :=
    (generator_order _).trans (orderOf_injective (normCorrected basis)
      (normCorrected_injective basis) d)
  have huorder : orderOf (generator (rootUnipotent (F:=F)))=p :=
    (generator_order _).trans (rootUnipotent_order p)
  have hcfinite : IsOfFinOrder (generator (normCorrected basis d)) :=
    orderOf_pos_iff.mp (hcorder.symm ▸ hdorder)
  have hufinite : IsOfFinOrder (generator (rootUnipotent (F:=F))) :=
    orderOf_pos_iff.mp (huorder.symm ▸ hp)
  obtain ⟨a,ha⟩ := finite_cyclic_power (generator (normCorrected basis d))
    ((coord x).1) hcfinite (generator_spans _ _)
  obtain ⟨v,hv⟩ := finite_cyclic_power (generator (rootUnipotent (F:=F)))
    ((coord x).2.1) hufinite (generator_spans _ _)
  obtain ⟨w,hw⟩ := finite_cyclic_power delta ((coord x).2.2)
    (isOfFinOrder_of_finite delta) (hdelta _)
  refine ⟨a,v,w,(coord).injective ?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,coordinates_c,coordinates_u,coordinates_delta]
  apply Prod.ext
  · change (coord x).1=generator (normCorrected basis d)^a*(1 : Cyc)^v*(1 : Cyc)^w
    simpa only [one_pow,mul_one] using ha.symm
  · apply Prod.ext
    · change (coord x).2.1=(1 : Unip)^a*generator (rootUnipotent (F:=F))^v*(1 : Unip)^w
      simpa only [one_pow,one_mul,mul_one] using hv.symm
    · change (coord x).2.2=(1 : T0)^a*(1 : T0)^v*delta^w
      simpa only [one_pow,one_mul] using hw.symm

set_option pp.maxSteps 20000 in
#check coordinates
set_option pp.maxSteps 20000 in
#check baseC_value
set_option pp.maxSteps 20000 in
#check baseU_value
set_option pp.maxSteps 20000 in
#check baseDelta_value
set_option pp.maxSteps 20000 in
#check original_base_words
end Feit.E7MixedOriginalBaseCoordinatesR49
