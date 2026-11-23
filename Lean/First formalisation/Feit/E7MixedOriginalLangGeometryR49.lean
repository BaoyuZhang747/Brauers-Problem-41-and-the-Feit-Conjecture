import Feit.E7MixedOriginalPrimeCoordinatesR49
import Feit.E7DiagonalConjugateTorusR44

/-! The original mixed lower subgroup uses the SAME two-factor prime Levi,
Lang witness b, cyclic element c and exponent m*j. All correction geometry
is deduced from the retained Lang and torus APIs. No invariance of the
mixed lower line is assumed: that line has the original twisted action. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalLangGeometryR49
open EndomorphismFixedPeriodR11
open E7MixedOriginalPrimeLeviR49 E7MixedOriginalPrimeCoordinatesR49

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

theorem original_lower_normal : L ≤ D :=
  LangCarrierGeometryR11.lower_le_normal sigma r hr LP hLP (c0^(m*j)) b hLang

theorem original_lower_fixed (l : L) : h*(l : I)*h⁻¹=l := by
  obtain ⟨l,rfl⟩ := (e).surjective l
  exact mul_inv_eq_iff_eq_mul.mpr
    (LangCarrierGeometryR11.element_commutes sigma r hr LP hLP (c0^(m*j)) b hLang l).eq

theorem original_power : h^r=(e c0 : I)^(m*j) := by
  rw [LangCarrierGeometryR11.element_power]
  exact congrArg (fun l : L => (l : I)) (map_pow e c0 (m*j))

theorem original_field_coset :
    QuotientGroup.mk' D h = QuotientGroup.mk' D
      (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) :=
  (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma r hr)).injective rfl

theorem original_period (horder : orderOf (automorphism sigma r hr)=r) :
    CyclicNormCarrier.period D h=r :=
  LangCarrierGeometryR11.element_period sigma r hr LP hLP (c0^(m*j)) b hLang horder

variable (C T0 : Subgroup X) (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (hC : iota.range ≤ C) (hb : b∈C)
local notation "T" => E7DiagonalOriginalTorusActionR44.torus sigma r hr T0 hT

include hC in
private theorem prime_lower_le : LP ≤ C := by
  rintro x ⟨z,rfl⟩
  exact hC ⟨factorsInclusion basis d z,rfl⟩

include hcentral hC hb in
theorem original_lower_torus_commute (l : L) (t : T) : Commute (l : I) (t : I) :=
  E7DiagonalOriginalTorusActionR44.conjugate_lower_commutes sigma r hr T0 hT
    C hcentral LP hLP (c0^(m*j)) b hb hLang (prime_lower_le iota basis d C hC) l t

include hcentral hb in
theorem original_lower_torus_disjoint (hbase : Disjoint LP T0) : Disjoint L T :=
  E7DiagonalConjugateTorusR44.conjugate_disjoint sigma r hr C LP T0 hT
    hcentral hLP hbase (c0^(m*j)) b hb hLang

include hcentral hb in
theorem original_diagonal_action
    (hstable : ∀ c : C, sigma (c : X)∈C)
    (theta : MulAut T0) (htheta : ∀ t : T0, (theta t : X)=sigma (t : X))
    (p : ℕ) (delta : T0) (hdelta : sigma (delta : X)=(delta : X)^p) :
    h*(E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT delta)*h⁻¹=
      (E7DiagonalOriginalTorusActionR44.torusMap sigma r hr T0 hT delta)^p := by
  let et := E7DiagonalOriginalTorusActionR44.torusEquiv sigma r hr T0 hT
  have hd : theta delta=delta^p := Subtype.ext ((htheta delta).trans hdelta)
  have he : E7DiagonalOriginalTorusActionR44.fieldAction sigma r hr T0 hT theta
      (et delta)=et (theta delta) := by
    simp only [E7DiagonalOriginalTorusActionR44.fieldAction,
      MulEquiv.trans_apply,MulEquiv.symm_apply_apply,et]
  have ha := E7DiagonalOriginalTorusActionR44.corrected_field_action sigma r hr T0 hT
    C hstable hcentral LP hLP (c0^(m*j)) b hb hLang theta htheta (et delta)
  rw [he,hd,map_pow] at ha
  exact ha.symm

set_option pp.maxSteps 20000 in
#check original_lower_fixed
set_option pp.maxSteps 20000 in
#check original_power
set_option pp.maxSteps 20000 in
#check original_field_coset
set_option pp.maxSteps 20000 in
#check original_period
set_option pp.maxSteps 20000 in
#check original_lower_torus_commute
set_option pp.maxSteps 20000 in
#check original_lower_torus_disjoint
set_option pp.maxSteps 20000 in
#check original_diagonal_action
end Feit.E7MixedOriginalLangGeometryR49
