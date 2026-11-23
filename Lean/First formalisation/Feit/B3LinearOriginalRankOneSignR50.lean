import Feit.B3LinearOriginalDiagonalAveragesR50
import Feit.CarterPrincipalRankOneParameterR19

/-! The original simple-reflection normalization.  The SAME rank-one induced
module is identified in the source dictionary with the linear twist of the
projective-line permutation module.  Its literal complement-sum formula,
not a quadratic or a prescribed HL sign, supplies the finite calculation.
The actual coinduced function law supplies the representative change.
The degree-ratio q is the existing R19 ordered-degree theorem applied to the
same coroot kernel. No classification or projective geometry is rebuilt. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators Classical
namespace Feit.B3LinearOriginalRankOneSignR50

section Complement
variable {X : Type*} [Fintype X]

def complementSum : Module.End ℂ (X → ℂ) where
  toFun f x := (∑ y, f y) - f x
  map_add' f g := by funext x; simp only [Pi.add_apply,Finset.sum_add_distrib]; ring
  map_smul' c f := by
    funext x
    change (∑ y,c*f y)-c*f x=c*((∑ y,f y)-f x)
    rw [mul_sub,Finset.mul_sum]

theorem complementSum_apply (f : X → ℂ) (x : X) :
    complementSum f x = ∑ y ∈ Finset.univ.erase x, f y := by
  classical
  change (∑ y, f y)-f x=_
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  ring

theorem complementSum_quadratic (q : ℕ) (hcard : Fintype.card X=q+1) :
    (complementSum (X:=X))^2=(q:ℂ) • 1+((q:ℂ)-1) • complementSum := by
  apply LinearMap.ext
  intro f
  funext x
  change ((∑ y, ((∑ z, f z)-f y))-((∑ z, f z)-f x))=
    (q:ℂ)*f x+((q:ℂ)-1)*((∑ z, f z)-f x)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hcard,Nat.cast_add,Nat.cast_one]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem original_rank_one_quadratic (q : ℕ) (hcard : Fintype.card X=q+1)
    (E : V ≃ₗ[ℂ] (X → ℂ)) (T : Module.End ℂ V)
    (hcoordinate : ∀ v x, E (T v) x=∑ y ∈ Finset.univ.erase x, E v y) :
    T^2=(q:ℂ) • 1+((q:ℂ)-1) • T := by
  have hT (v : V) : E (T v)=complementSum (E v) := by
    funext x
    rw [hcoordinate,complementSum_apply]
  apply LinearMap.ext
  intro v
  apply E.injective
  change E (T (T v))=E ((q:ℂ) • v+((q:ℂ)-1) • T v)
  rw [hT,hT,map_add,map_smul,map_smul,hT]
  exact congrArg (fun L : Module.End ℂ (X → ℂ) => L (E v))
    (complementSum_quadratic q hcard)
end Complement

section Representative
open Representation B3LinearOriginalInducedResponseR48
variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

theorem original_representative_change
    (U : Type*) [Fintype U] (u : U → G) (P n : G) (t : B)
    (hn : n=P*(t:G)) (epsilon0 : ℂ) (ht : (beta t⁻¹:ℂ)=epsilon0)
    (A T : Module.End ℂ (Space B beta))
    (hA : ∀ f x i, (A f).val x i=∑ z, f.val (P⁻¹*u z*x) i)
    (hT : ∀ f x i, (T f).val x i=∑ z, f.val (n⁻¹*u z*x) i) :
    T=epsilon0 • A := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x i
  change (T f).val x i=epsilon0*(A f).val x i
  rw [hT,hA,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have h := congrFun (f.property t⁻¹ (P⁻¹*u z*x)) i
  change f.val ((t:G)⁻¹*(P⁻¹*u z*x)) i=
    (beta t⁻¹:ℂ)*f.val (P⁻¹*u z*x) i at h
  rw [ht] at h
  simpa only [hn,mul_inv_rev,mul_assoc] using h
end Representative

section Torus
variable {H L : Type*} [CommGroup H] [Group L]

def corootCoordinates (i : Fin 2) (x : H) : Fin 3 → H :=
  if i=0 then ![x,x⁻¹,1] else ![1,x,x⁻¹]

def representativeCoordinates (i : Fin 2) (z : H) : Fin 3 → H :=
  if i=0 then ![z,1,1] else ![1,z,1]

theorem corootCoordinates_product (i : Fin 2) (x : H) :
    (∏ j, corootCoordinates i x j)=1 := by
  fin_cases i <;> simp [corootCoordinates,Fin.prod_univ_succ]

theorem representativeCoordinates_product (i : Fin 2) (z : H) :
    (∏ j, representativeCoordinates i z j)=z := by
  fin_cases i <;> simp [representativeCoordinates,Fin.prod_univ_succ]

variable (coord : L →* (Fin 3 → H)) (kappa : H →* ℂˣ) (beta : L →* ℂˣ)
  (hbeta : ∀ b, beta b=kappa (∏ j,coord b j))

include hbeta in
theorem original_coroot_kernel (b : L) (i : Fin 2) (x : H)
    (hcoord : coord b=corootCoordinates i x) : beta b=1 := by
  rw [hbeta,hcoord,corootCoordinates_product,map_one]

include hbeta in
theorem original_representative_scalar (t : L) (i : Fin 2) (z : H)
    (hcoord : coord t⁻¹=representativeCoordinates i z) : beta t⁻¹=kappa z := by
  rw [hbeta,hcoord,representativeCoordinates_product]

theorem original_kappa_involution (z : H) (hz : z^2=1) :
    (kappa z:ℂ)^2=1 := by
  have h := congrArg (fun u : ℂˣ => (u:ℂ)) (congrArg kappa hz)
  simpa only [map_pow,map_one,Units.val_pow_eq_pow_val,Units.val_one] using h
end Torus

section Scalar
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem original_signed_quadratic (q : ℕ) (epsilon0 : ℂ)
    (hepsilon : epsilon0^2=1) (A T : Module.End ℂ V)
    (hchange : T=epsilon0 • A)
    (hquadratic : T^2=(q:ℂ) • 1+((q:ℂ)-1) • T) :
    A^2=(q:ℂ) • 1+(epsilon0*((q:ℂ)-1)) • A := by
  have hback : epsilon0 • T=A := by
    rw [hchange,smul_smul,←pow_two,hepsilon,one_smul]
  calc
    A^2=(epsilon0 • T)*(epsilon0 • T) := by rw [hback,pow_two]
    _=T^2 := by
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two,hepsilon,one_smul,pow_two]
    _=(q:ℂ) • 1+((q:ℂ)-1) • T := hquadratic
    _=_ := by rw [hchange,smul_smul,mul_comm ((q:ℂ)-1) epsilon0]

theorem original_HL_epsilon (q : ℕ) (hq : 1<q) (epsilon0 epsilonHL : ℂ)
    (hepsilon : epsilon0^2=1) (A T : Module.End ℂ V) (hA : A≠0)
    (hchange : T=epsilon0 • A)
    (hquadratic : T^2=(q:ℂ) • 1+((q:ℂ)-1) • T)
    (hHL : A^2=(q:ℂ) • 1+(epsilonHL*((q:ℂ)-1)) • A) :
    epsilonHL=epsilon0 := by
  have h := (original_signed_quadratic q epsilon0 hepsilon A T hchange hquadratic).symm.trans hHL
  have hs := smul_left_injective ℂ hA (add_left_cancel h)
  have hqC : (q:ℂ)-1≠0 := by
    have hqN : q≠1 := by omega
    exact sub_ne_zero.mpr (by exact_mod_cast hqN)
  exact (mul_right_cancel₀ hqC hs).symm

theorem original_HL_scaled_quadratic (q : ℕ) (hq : 0<q) (epsilonHL : ℂ)
    (B : Module.End ℂ V)
    (hHL : B^2=(q:ℂ)⁻¹ • 1+(epsilonHL*((q:ℂ)-1)/(q:ℂ)) • B) :
    ((q:ℂ) • B)^2=(q:ℂ) • 1+
      (epsilonHL*((q:ℂ)-1)) • ((q:ℂ) • B) := by
  have hqC : (q:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [←pow_two B,hHL,smul_add,smul_smul,smul_smul,smul_smul]
  congr 1 <;> congr 1 <;> field_simp [hqC] <;> ring

theorem original_HL_sign_from_raw (q : ℕ) (hq : 1<q) (epsilon0 epsilonHL : ℂ)
    (hepsilon : epsilon0^2=1) (B T : Module.End ℂ V) (hB : B≠0)
    (hchange : T=epsilon0 • ((q:ℂ) • B))
    (hquadratic : T^2=(q:ℂ) • 1+((q:ℂ)-1) • T)
    (hHL : B^2=(q:ℂ)⁻¹ • 1+(epsilonHL*((q:ℂ)-1)/(q:ℂ)) • B) :
    epsilonHL=epsilon0 := by
  have hqC : (q:ℂ)≠0 := by exact_mod_cast (show q≠0 by omega)
  exact original_HL_epsilon q hq epsilon0 epsilonHL hepsilon ((q:ℂ) • B) T
    (smul_ne_zero hqC hB) hchange hquadratic
    (original_HL_scaled_quadratic q (by omega) epsilonHL B hHL)
end Scalar

set_option pp.maxSteps 20000 in
#check complementSum_quadratic
set_option pp.maxSteps 20000 in
#check original_rank_one_quadratic
set_option pp.maxSteps 20000 in
#check original_representative_change
set_option pp.maxSteps 20000 in
#check original_coroot_kernel
set_option pp.maxSteps 20000 in
#check original_representative_scalar
set_option pp.maxSteps 20000 in
#check original_signed_quadratic
set_option pp.maxSteps 20000 in
#check original_HL_epsilon
set_option pp.maxSteps 20000 in
#check original_HL_sign_from_raw
end Feit.B3LinearOriginalRankOneSignR50
