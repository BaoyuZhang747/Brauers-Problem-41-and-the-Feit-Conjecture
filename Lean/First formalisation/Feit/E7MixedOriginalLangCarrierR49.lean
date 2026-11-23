import Feit.E7MixedOriginalLangGeometryR49
import Feit.E7DiagonalProductCarrierR43
import Feit.E7MixedOriginalCarrierGeometryR49

/-! The original mixed H=(L*T)<h>, constructed from the SAME Lang data.
Only the group normalizer output of exists_product_line is reused, with
its trivial auxiliary line. That line is never identified with mixed beta.
The retained actual carrier theorem then gives the supplement/properness. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped IsMulCommutative
namespace Feit.E7MixedOriginalLangCarrierR49
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalPrimeCoordinatesR49 E7MixedOriginalLangGeometryR49
variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]
  (iota : Levi F →* X) (hiota : Function.Injective iota)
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
local notation "I" => LangCarrierGeometryR11.Ambient sigma r hr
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
local notation "B" => (L ⊔ T : Subgroup I)
local notation "H" => CyclicNormCarrier.carrier B h
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr

include hcentral hC hb hbase hstable htheta in
theorem original_normalizer : h∈Subgroup.normalizer (B : Set I) := by
  have hc := original_lower_torus_commute iota hiota basis d sigma r hr hprime m j b hLang
    C T0 hT hcentral hC hb
  have hd := original_lower_torus_disjoint iota hiota basis d sigma r hr hprime m j b hLang
    C T0 hT hcentral hb hbase
  have hf := original_lower_fixed iota hiota basis d sigma r hr hprime m j b hLang
  have ht := E7DiagonalOriginalTorusActionR44.corrected_field_action sigma r hr T0 hT
    C hstable hcentral LP hLP (c0^(m*j)) b hb hLang theta htheta
  obtain ⟨aux,_,_,_,hn,_⟩ := E7DiagonalProductCarrierR43.exists_product_line L T hc hd
    (1 : L→*ℂˣ) h hf (E7DiagonalOriginalTorusActionR44.fieldAction sigma r hr T0 hT theta) ht
  exact hn

theorem original_base_le_normal : B≤D :=
  sup_le (original_lower_normal iota hiota basis d sigma r hr hprime m j b hLang)
    (E7DiagonalOriginalTorusActionR44.torus_le_normal sigma r hr T0 hT)

theorem original_generator_spans : D⊔Subgroup.zpowers h=⊤ := by
  have hq : Subgroup.zpowers (QuotientGroup.mk' D h)=⊤ := by
    rw [original_field_coset iota hiota basis d sigma r hr hprime m j b hLang]
    exact top_unique (fun x _ => CyclicAutomorphismAmbient.generator_spans
      (automorphism sigma r hr) x)
  simpa only [CyclicNormCarrier.carrier,bot_sup_eq] using
    (CyclicNormCarrier.ambient_cover D (⊥ : Subgroup I) h hq)

include hcentral hC hb hbase in
theorem original_base_commutative : IsMulCommutative B := by
  letI : IsMulCommutative L := by
    change IsMulCommutative (LangCarrierGeometryR11.embedding sigma r hr LP hLP (c0^(m*j)) b hLang).range
    infer_instance
  letI : IsMulCommutative T := by
    change IsMulCommutative (E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT).range
    infer_instance
  let ep := FixedCoverCarrierLineR36.productEquiv L T
    (original_lower_torus_commute iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hC hb)
    (original_lower_torus_disjoint iota hiota basis d sigma r hr hprime m j b hLang C T0 hT hcentral hb hbase)
  apply IsMulCommutative.of_comm
  intro x y
  obtain ⟨x,rfl⟩ := ep.surjective x
  obtain ⟨y,rfl⟩ := ep.surjective y
  rw [←map_mul,←map_mul,mul_comm x y]

theorem original_power_mem (horder : orderOf (automorphism sigma r hr)=r) :
    h^CyclicNormCarrier.period D h∈B := by
  rw [original_period iota hiota basis d sigma r hr hprime m j b hLang horder,
    original_power iota hiota basis d sigma r hr hprime m j b hLang]
  exact (show L≤B from le_sup_left) ((L).pow_mem (e c0).property (m*j))

include hcentral hC hb hbase hstable htheta in
theorem original_intersection (horder : orderOf (automorphism sigma r hr)=r) : H⊓D=B :=
  E7MixedOriginalCarrierGeometryR49.original_intersection D B h
    (original_base_le_normal iota hiota basis d sigma r hr hprime m j b hLang T0 hT)
    (original_normalizer iota hiota basis d sigma r hr hprime m j b hLang
      C T0 hT hcentral hC hb hbase hstable theta htheta)
    (original_power_mem iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder)

include hC hb in
theorem original_lower_derived [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)] : L≤S := by
  have hLC : LP≤C := by
    rintro x ⟨z,rfl⟩
    exact hC ⟨factorsInclusion basis d z,rfl⟩
  exact E7DiagonalE6DerivedR44.conjugate_lower_le_derived sigma r hr C LP hLC hLP
    (c0^(m*j)) b hb hLang

include hcentral hC hb hbase hstable htheta in
theorem original_cover_and_proper
    [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)]
    (horder : orderOf (automorphism sigma r hr)=r)
    (hgate : commutator (fixed sigma r)⊔(Subgroup.inclusion hT).range=⊤)
    (hnonabelian : ¬IsMulCommutative S) : S⊔H=⊤ ∧ S⊓H<S := by
  letI := original_base_commutative iota hiota basis d sigma r hr hprime m j b hLang
    C T0 hT hcentral hC hb hbase
  have hLS := original_lower_derived iota hiota basis d sigma r hr hprime m j b hLang C hC hb
  have hSB : S⊔B=D := by
    rw [←sup_assoc,sup_of_le_left hLS]
    exact E7DiagonalConjugateTorusR44.original_gate sigma r hr T0 hT hgate
  have hSD : S≤D := by
    rintro x ⟨y,hy,rfl⟩
    change (SemidirectProduct.inl y : I).right=1
    rfl
  exact E7MixedOriginalCarrierGeometryR49.original_cover_and_proper S D B h hSD
    (original_base_le_normal iota hiota basis d sigma r hr hprime m j b hLang T0 hT) hSB
    (original_generator_spans iota hiota basis d sigma r hr hprime m j b hLang)
    (original_normalizer iota hiota basis d sigma r hr hprime m j b hLang
      C T0 hT hcentral hC hb hbase hstable theta htheta)
    (original_power_mem iota hiota basis d sigma r hr hprime m j b hLang T0 hT horder) hnonabelian

set_option pp.maxSteps 20000 in
#check original_normalizer
set_option pp.maxSteps 20000 in
#check original_intersection
set_option pp.maxSteps 20000 in
#check original_lower_derived
set_option pp.maxSteps 20000 in
#check original_cover_and_proper
end Feit.E7MixedOriginalLangCarrierR49
