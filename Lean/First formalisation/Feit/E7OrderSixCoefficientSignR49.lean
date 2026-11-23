import Feit.E7MixedQuotientCocycleR48
import Feit.LinearCharacterGalois

/-! The actual nontrivial quotient line is the unique C2 sign, and its
retained canonical cyclotomic lift supplies the SAME sign in the upper
coefficient field. Only literal group quotient-coordinate identifications
are additional inputs; no scalar-factor or matrix outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixCoefficientSignR49
open E7MixedQuotientCocycleR48

variable {D : Type} [Group D] (S : Subgroup D) [S.Normal]
  (e : (D ⧸ S) ≃* C2) (lambda : D →* ℂˣ)
  (hnormal : ∀ n : S, lambda (n : D)=1) (hne : lambda≠1)

include hnormal hne in
theorem original_quotient_sign (d : D) :
    lambda d=signHom (-1 : ℂˣ) (by simp) (e (QuotientGroup.mk' S d)) := by
  let ell : D ⧸ S →* ℂˣ := QuotientGroup.lift S lambda (by
    intro n hn
    change lambda n=1
    exact hnormal ⟨n,hn⟩)
  let line : C2 →* ℂˣ := ell.comp e.symm.toMonoidHom
  let g : C2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hg (x : C2) : g^x.toAdd.val=x := by
    apply Multiplicative.toAdd.injective
    change (x.toAdd.val : ℕ) • (1 : ZMod 2)=x.toAdd
    simpa only [nsmul_eq_mul,mul_one] using ZMod.natCast_zmod_val x.toAdd
  have hgn : line g≠1 := by
    intro he
    apply hne
    apply MonoidHom.ext
    intro x
    change ell (QuotientGroup.mk' S x)=1
    rw [←e.symm_apply_apply (QuotientGroup.mk' S x)]
    change line (e (QuotientGroup.mk' S x))=1
    rw [←hg (e (QuotientGroup.mk' S x)),map_pow,he,one_pow]
  have hg2 : g^2=1 := by decide
  have hs : line g ^ 2=1 := by rw [←map_pow,hg2,map_one]
  have hm : line g=(-1 : ℂˣ) := by
    apply Units.ext
    have hc : (line g : ℂ)^2=1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
        congrArg (fun z : ℂˣ => (z : ℂ)) hs
    exact (sq_eq_one_iff.mp hc).resolve_left (fun h => hgn (Units.ext h))
  have hline (x : C2) : line x=(-1 : ℂˣ)^x.toAdd.val := by
    calc
      line x=line (g^x.toAdd.val) := congrArg line (hg x).symm
      _=(line g)^x.toAdd.val := map_pow line g _
      _=(-1 : ℂˣ)^x.toAdd.val := by rw [hm]
  change ell (QuotientGroup.mk' S d)=(-1 : ℂˣ)^(e (QuotientGroup.mk' S d)).toAdd.val
  calc
    ell (QuotientGroup.mk' S d)=line (e (QuotientGroup.mk' S d)) := by
      change ell (QuotientGroup.mk' S d)=ell (e.symm (e (QuotientGroup.mk' S d)))
      rw [e.symm_apply_apply]
    _=_ := hline _

variable [Finite D]

include hnormal hne in
theorem original_coefficient_sign (d : D) :
    LinearCharacterGalois.closure lambda d=
      signHom (-1 : cyclotomicClosureˣ) (by simp) (e (QuotientGroup.mk' S d)) := by
  apply Units.ext
  apply Subtype.ext
  rw [LinearCharacterGalois.closure_coe]
  have h := congrArg (fun z : ℂˣ => (z : ℂ))
    (original_quotient_sign S e lambda hnormal hne d)
  simpa [E7MixedQuotientCocycleR48.signHom] using h

include hnormal hne in
/-- Exact original quotient coordinates supply PRODUCT's sign equation. -/
theorem original_coefficient_sign_model
    {A : Type} [Group A] (N : Subgroup A) [N.Normal]
    (f : ℕ) (model : (A ⧸ N) ≃* C2 × Cf f) (left : A → D)
    (hcoordinates : ∀ a : A,
      e (QuotientGroup.mk' S (left a))=(model (QuotientGroup.mk' N a)).1) :
    ∀ a : A, LinearCharacterGalois.closure lambda (left a)=
      signHom (-1 : cyclotomicClosureˣ) (by simp)
        ((model (QuotientGroup.mk' N a)).1) := by
  intro a
  rw [original_coefficient_sign S e lambda hnormal hne,hcoordinates]

set_option pp.maxSteps 20000 in
#check original_quotient_sign
set_option pp.maxSteps 20000 in
#check original_coefficient_sign
set_option pp.maxSteps 20000 in
#check original_coefficient_sign_model
end Feit.E7OrderSixCoefficientSignR49
