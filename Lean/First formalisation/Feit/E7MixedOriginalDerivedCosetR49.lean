import Feit.E7MixedOriginalLangGeometryR49

/-! The SAME Lang correction belongs to the derived normal subgroup S.
Its actual left component is in the same perfect C^Fq. This identifies h
with the original field generator modulo S, as required by the mixed sign
and quotient-coordinate calculations. No coset outcome is supplied. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalDerivedCosetR49
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalPrimeCoordinatesR49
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


variable (C : Subgroup X) (hb : b∈C)
  (hstable : ∀ c : C, sigma (c : X)∈C)
  [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)]
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr
local notation "phi" => (SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr)) : I)

include hb hstable in
theorem original_left_mem_derived : (h).left∈commutator (fixed sigma r) := by
  let inclusion : (C⊓fixed sigma r : Subgroup X) →* fixed sigma r :=
    Subgroup.inclusion inf_le_right
  letI : Group.IsPerfect inclusion.range := Group.IsPerfect.range inclusion
  have hi : inclusion.range≤commutator (fixed sigma r) := by
    rw [←Subgroup.commutator_eq_self (H:=inclusion.range),commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  apply hi
  refine ⟨⟨(h).left.val,?_,(h).left.property⟩,rfl⟩
  change b*(sigma b)⁻¹∈C
  exact C.mul_mem hb (C.inv_mem (hstable ⟨b,hb⟩))

include hb hstable in
theorem original_correction_mem_derived : h*phi⁻¹∈S := by
  have hh : h=SemidirectProduct.inl (h).left*phi :=
    SemidirectProduct.mk_eq_inl_mul_inr _ _
  have he : h*phi⁻¹=SemidirectProduct.inl (h).left := mul_inv_eq_iff_eq_mul.mpr hh
  rw [he]
  exact ⟨(h).left,original_left_mem_derived iota hiota basis d sigma r hr hprime
    m j b hLang C hb hstable,rfl⟩

include hb hstable in
theorem original_derived_coset
    [hSN : (E7DiagonalE6DerivedR44.derived sigma r hr).Normal] :
    QuotientGroup.mk' S h=QuotientGroup.mk' S phi := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  simpa only [div_eq_mul_inv] using
    original_correction_mem_derived iota hiota basis d sigma r hr hprime m j b hLang C hb hstable

include hb hstable in
theorem original_power_derived_coset
    [hSN : (E7DiagonalE6DerivedR44.derived sigma r hr).Normal] (k : ℕ) :
    QuotientGroup.mk' S (h^k)=QuotientGroup.mk' S (phi^k) := by
  rw [map_pow,map_pow,original_derived_coset iota hiota basis d sigma r hr hprime
    m j b hLang C hb hstable]

set_option pp.maxSteps 20000 in
#check original_left_mem_derived
set_option pp.maxSteps 20000 in
#check original_correction_mem_derived
set_option pp.maxSteps 20000 in
#check original_derived_coset
set_option pp.maxSteps 20000 in
#check original_power_derived_coset
end Feit.E7MixedOriginalDerivedCosetR49
