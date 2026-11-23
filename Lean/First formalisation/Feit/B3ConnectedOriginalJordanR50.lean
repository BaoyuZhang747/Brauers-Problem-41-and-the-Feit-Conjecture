import Feit.G2OrderTwoJordanRationalityR30
import Feit.B3ConnectedOriginalGeometryR50

/-! The original connected B3 involution and its arbitrary centralizer labels.
The retained order-two SV argument is applied without the old G2 four-label
index. The same classical unipotent characters supply rationality and their
separate positive-field invariance. No invariance of an original SO7 character
or label is assumed. The actual product-centralizer/ordinary covariance and
compatible Jordan-family applications remain precise published source data. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalJordanR50
open G2IsolatedJordanAdapterR30 (RootPower)
open B3ConnectedOriginalGeometryR50

theorem parameter_square {K : Type*} [Field K] :
    (parameterMatrix : Matrix (Fin 6) (Fin 6) K)^2=1 := by
  rw [pow_two,parameterMatrix,Matrix.diagonal_mul_diagonal]
  calc
    Matrix.diagonal (fun i : Fin 6 =>
      (if i.val<2 then (1:K) else -1)*(if i.val<2 then 1 else -1)) =
        Matrix.diagonal (fun _ : Fin 6 => (1:K)) := by
      congr 1
      funext i
      split_ifs <;> simp
    _ = 1 := Matrix.diagonal_one

theorem original_order_two {K D : Type*} [Field K] [Group D]
    (rho : D →* (Matrix (Fin 6) (Fin 6) K)ˣ) (hrho : Function.Injective rho)
    (s : D) (hs : (rho s : Matrix (Fin 6) (Fin 6) K)=parameterMatrix)
    (h2 : (2:K)≠0) : orderOf s=2 := by
  apply orderOf_eq_prime
  · apply hrho
    apply Units.ext
    simpa only [map_pow,map_one,Units.val_pow_eq_pow_val,Units.val_one,hs] using
      (parameter_square (K:=K))
  · intro h
    have hm : (parameterMatrix : Matrix (Fin 6) (Fin 6) K)=1 := by
      rw [← hs,h,map_one,Units.val_one]
    have hn : (-1:K)=1 := by
      simpa only [parameterMatrix,Matrix.diagonal_apply_eq,show ¬ ((2:Fin 6).val<2) by decide,
        if_false,Matrix.one_apply_eq] using congrArg (fun A => A (2:Fin 6) (2:Fin 6)) hm
    apply h2
    have hh := congrArg (fun x : K => (1:K)+x) hn
    simpa only [add_neg_cancel,← two_mul,mul_one] using hh.symm

structure Source {T D I : Type*} [Group T] [Group D] (s : D) (phi : MulAut T) where
  character : I → Irr T
  unipotent : I → Irr (Subgroup.centralizer ({s} : Set D))
  unipotent_injective : Function.Injective unipotent
  unipotent_rational : ∀ i x, ∃ c : ℚ, unipotent i x=(c:ℂ)
  conjugationLabel : D → Equiv.Perm I
  coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm I
  conjugation_character : ∀ (w : Subgroup.centralizer ({s} : Set D)) i x,
    unipotent (conjugationLabel w.val i) x=unipotent i (w*x*w⁻¹)
  coefficient_character : ∀ tau i x,
    unipotent (coefficientLabel tau i) x=tau (unipotent i x)
  centralizerField : MulAut (Subgroup.centralizer ({s} : Set D))
  fieldLabel : Equiv.Perm I
  field_unipotent : ∀ i x, unipotent i (centralizerField x)=unipotent i x
  field_character : ∀ i x,
    unipotent (fieldLabel i) x=unipotent i (centralizerField x)
  ordinary_covariance : ∀ i g, character i g=character (fieldLabel i) (phi.symm g)
  sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Monoid.exponent T) ∧ RootPower (Monoid.exponent T) tau r ∧
      (∃ w : D, w*s*w⁻¹=s^r) ∧
      ∀ w : D, w*s*w⁻¹=s^r → conjugationLabel w i=coefficientLabel tau i) →
    (character i).field≤⊥

variable {T D I : Type*} [Group T] [Group D]
  (s : D) (phi : MulAut T) (J : Source (I:=I) s phi)

theorem coefficient_label_fixed (tau : ℂ ≃ₐ[ℚ] ℂ) (i : I) :
    J.coefficientLabel tau i=i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro x
  rw [J.coefficient_character]
  obtain ⟨c,hc⟩ := J.unipotent_rational i x
  rw [hc]
  exact map_ratCast tau c

theorem inner_label_fixed (w : Subgroup.centralizer ({s} : Set D)) (i : I) :
    J.conjugationLabel w.val i=i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro x
  rw [J.conjugation_character,Irr.apply_conj]

theorem original_field_eq_bot [Finite T] (hs : orderOf s=2)
    (t : T) (ht : t^2=1) (hne : t≠1) (i : I) :
    (J.character i).field=⊥ := by
  apply le_antisymm _ bot_le
  apply J.sv_criterion i
  intro tau
  have hm : 0<Monoid.exponent T := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨r,_hrlt,hr,hroot⟩ := TorusFourierCoefficientFieldR3.exists_root_power_action hm
    (Complex.isPrimitiveRoot_exp (Monoid.exponent T) hm.ne') tau
  have hdiv : 2∣Monoid.exponent T := by
    have horder : orderOf t=2 := orderOf_eq_prime ht hne
    rw [← horder]
    exact Monoid.order_dvd_exponent t
  have hodd : Odd r := Nat.coprime_two_right.mp (hr.of_dvd_right hdiv)
  have hpower : s^r=s := by
    obtain ⟨k,rfl⟩ := hodd
    have hsquare : s^2=1 := by rw [← hs]; exact pow_orderOf_eq_one s
    rw [pow_add,pow_mul,hsquare,one_pow,one_mul,pow_one]
  refine ⟨r,hr,hroot,⟨1,by simp [hpower]⟩,?_⟩
  intro w hw
  rw [hpower] at hw
  have hmem : w∈Subgroup.centralizer ({s}:Set D) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hw)
  exact (inner_label_fixed s phi J ⟨w,hmem⟩ i).trans
    (coefficient_label_fixed s phi J tau i).symm

theorem original_field_label_fixed (i : I) : J.fieldLabel i=i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro x
  rw [J.field_character,J.field_unipotent]

theorem original_positive_field_fixed (i : I) (g : T) :
    J.character i (phi g)=J.character i g := by
  rw [J.ordinary_covariance i (phi g),phi.symm_apply_apply,original_field_label_fixed s phi J i]

set_option pp.maxSteps 20000 in
#check parameter_square
set_option pp.maxSteps 20000 in
#check original_order_two
set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check coefficient_label_fixed
set_option pp.maxSteps 20000 in
#check inner_label_fixed
set_option pp.maxSteps 20000 in
#check original_field_eq_bot
set_option pp.maxSteps 20000 in
#check original_field_label_fixed
set_option pp.maxSteps 20000 in
#check original_positive_field_fixed
end Feit.B3ConnectedOriginalJordanR50
