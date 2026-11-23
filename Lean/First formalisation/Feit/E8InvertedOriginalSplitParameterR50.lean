import Feit.E8InvertedOriginalInitialReductionR50

/-! On the SAME split-torus representative, the original order dividing
p+1 gives positive-Frobenius inversion. Even field degree makes that point
rational. The retained rational-conjugacy calculation then corrects the
original geometric transporter without changing either parameter. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalSplitParameterR50
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {D : Type*} [Group D]

theorem original_parameter_inverted (sigma : MulAut D) (t : D)
    (p m : ℕ) (ht : t^m=1) (hm : m ∣ p+1) (hsigma : sigma t=t^p) :
    sigma t=t⁻¹ := by
  obtain ⟨k,hk⟩ := hm
  have hpow : t^(p+1)=1 := by rw [hk,pow_mul,ht,one_pow]
  rw [hsigma]
  exact eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_succ] using hpow)

theorem original_parameter_fixed (sigma : MulAut D) (t : D)
    (f : ℕ) (hf : Even f) (hinv : sigma t=t⁻¹) :
    (sigma^f) t=t := by
  have htwo : (sigma^2) t=t := by
    rw [pow_two,MulAut.mul_apply,hinv,map_inv,hinv,inv_inv]
  have heven (k : ℕ) : (sigma^(2*k)) t=t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega,pow_add,MulAut.mul_apply,htwo,ih]
  obtain ⟨k,rfl⟩ := hf
  simpa only [two_mul] using heven k

/-- Same original s, same split-torus representative t, same geometric x;
only connected-centralizer Lang is a published existence input. -/
theorem original_split_standardization (sigma : MulAut D)
    (p f m : ℕ) (hf : Even f) (s : fixedSubgroup (sigma^f))
    (t : D) (ht : t^m=1) (hm : m ∣ p+1) (hsigma : sigma t=t^p)
    (x : D) (hx : x*(s:D)*x⁻¹=t)
    (hLang : Function.Surjective (lang (centralizerFrobenius (sigma^f) s))) :
    sigma t=t⁻¹ ∧ ∃ u : fixedSubgroup (sigma^f), (u:D)*(s:D)*(u:D)⁻¹=t := by
  have hinv := original_parameter_inverted sigma t p m ht hm hsigma
  have hfixed := original_parameter_fixed sigma t f hf hinv
  obtain ⟨u,hu⟩ := E8InvertedOriginalInitialReductionR50.original_rational_conjugacy
    (sigma^f) s ⟨t,hfixed⟩ x hx hLang
  exact ⟨hinv,u,congrArg Subtype.val hu⟩

set_option pp.maxSteps 20000 in
#check original_parameter_inverted
#check original_parameter_fixed
set_option pp.maxSteps 20000 in
#check original_split_standardization
end Feit.E8InvertedOriginalSplitParameterR50
