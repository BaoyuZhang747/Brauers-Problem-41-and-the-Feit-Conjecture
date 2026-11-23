import Feit.LangCarrierGeometryR11

/-! The exact commutative-torus norm/kernel calculation in the order-thirty
argument. Only connected Lang surjectivity on the same torus is supplied.
Finite norm surjectivity and equal-norm twisted conjugacy are deductions.
The point endomorphism is used directly; no inverse scheme Frobenius. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalTorusLangNormR51
open LangNormCarrier

variable {T : Type*} [CommGroup T] (F : T →* T) (r : ℕ)

theorem norm_mul (x y : T) :
    twistedProduct F (x*y) r = twistedProduct F x r * twistedProduct F y r := by
  induction r with
  | zero => simp [twistedProduct]
  | succ r ih =>
    rw [twistedProduct, ih, iterate_map_mul, twistedProduct, twistedProduct]
    ac_rfl

def normHom : T →* T where
  toFun x := twistedProduct F x r
  map_one' := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [twistedProduct, ih]
      have h : F^[r] (1 : T) = 1 := Function.IsFixedPt.iterate F.map_one r
      rw [h, mul_one]
  map_mul' := norm_mul F r

theorem norm_surjective_on_fixed
    (hLang : Function.Surjective (fun a : T => a⁻¹ * F^[r] a))
    (n : T) (hn : F n=n) :
    ∃ x : T, F^[r] x=x ∧ twistedProduct F x r=n := by
  obtain ⟨a,ha⟩ := hLang n⁻¹
  exact ⟨lift F a, lift_fixed F r a n ha hn,
    norm_lift_of_commute F r a n ha (Commute.all a n)⟩

theorem norm_eq_one_iff_fixed_lang
    (hLang : Function.Surjective (lift F)) (x : T) :
    twistedProduct F x r=1 ↔ ∃ a : T, F^[r] a=a ∧ x=lift F a := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := hLang x
    have ht : a*(F^[r] a)⁻¹=1 := by
      rw [← twistedProduct_lift F a r,ha,hx]
    exact ⟨a,(mul_inv_eq_one.mp ht).symm,ha.symm⟩
  · rintro ⟨a,ha,rfl⟩
    rw [twistedProduct_lift,ha,mul_inv_cancel]

theorem equal_norm_iff_fixed_twisted_conjugate
    (hLang : Function.Surjective (lift F)) (x y : T) :
    twistedProduct F x r=twistedProduct F y r ↔
      ∃ a : T, F^[r] a=a ∧ y=a*x*(F a)⁻¹ := by
  constructor
  · intro h
    have hk : twistedProduct F (y*x⁻¹) r=1 := by
      change normHom F r (y*x⁻¹)=1
      rw [map_mul,map_inv]
      change twistedProduct F y r*(twistedProduct F x r)⁻¹=1
      rw [h,mul_inv_cancel]
    obtain ⟨a,ha,he⟩ := (norm_eq_one_iff_fixed_lang F r hLang (y*x⁻¹)).mp hk
    refine ⟨a,ha,?_⟩
    calc
      y=(y*x⁻¹)*x := by simp [mul_assoc]
      _=lift F a*x := by rw [he]
      _=a*x*(F a)⁻¹ := by unfold lift; ac_rfl
  · rintro ⟨a,ha,rfl⟩
    have he : a*x*(F a)⁻¹=lift F a*x := by unfold lift; ac_rfl
    rw [he,norm_mul,twistedProduct_lift,ha,mul_inv_cancel,one_mul]

end Feit.E8CubicOriginalTorusLangNormR51
