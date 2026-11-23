import Feit.CarterRelativeActionR14

/-! A finite-order shear is trivial in characteristic zero. Consequently,
two linear maps negating one direction and displacing only along that line
are equal when their quotient has finite order. No metric is used. -/
noncomputable section
namespace Feit.FiniteOrderLineDisplacementR16

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

theorem pow_apply (e : V ≃ₗ[K] V) (r : V) (hr : e r = r)
    (hline : ∀ x, e x - x ∈ Submodule.span K {r}) (n : ℕ) (x : V) :
    (e ^ n) x = x + (n : K) • (e x - x) := by
  have hd : e (e x - x) = e x - x := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline x)
    rw [← hc, map_smul, hr]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul, hd,
      Nat.cast_succ, add_smul, one_smul]
    abel

theorem eq_one_of_finite_order (e : V ≃ₗ[K] V) (r : V) (hr : e r = r)
    (hline : ∀ x, e x - x ∈ Submodule.span K {r}) (hfinite : IsOfFinOrder e) :
    e = 1 := by
  obtain ⟨n, hn, hp⟩ := hfinite.exists_pow_eq_one
  apply LinearEquiv.ext
  intro x
  have hx := pow_apply e r hr hline n x
  rw [hp, LinearEquiv.coe_one, id_eq] at hx
  have hz : (n : K) • (e x - x) = 0 := by
    exact add_left_cancel (show x + (n : K) • (e x - x) = x + 0 by simpa using hx.symm)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hnK)

theorem eq_of_negating_line (f g : V ≃ₗ[K] V) (r : V)
    (hf : f r = -r) (hg : g r = -r)
    (hfline : ∀ x, f x - x ∈ Submodule.span K {r})
    (hgline : ∀ x, g x - x ∈ Submodule.span K {r})
    (hfinite : IsOfFinOrder (f * g.symm)) : f = g := by
  have hginv : g.symm r = -r := by
    apply g.injective
    simp only [g.apply_symm_apply, map_neg, hg, neg_neg]
  have hfix : (f * g.symm) r = r := by
    simp only [LinearEquiv.mul_apply, hginv, map_neg, hf, neg_neg]
  have hline : ∀ x, (f * g.symm) x - x ∈ Submodule.span K {r} := by
    intro x
    have hi := (Submodule.span K {r}).neg_mem (hgline (g.symm x))
    simp only [g.apply_symm_apply, neg_sub] at hi
    have hs := (Submodule.span K {r}).add_mem (hfline (g.symm x)) hi
    simpa only [LinearEquiv.mul_apply, sub_add_sub_cancel] using hs
  have he := eq_one_of_finite_order (f * g.symm) r hfix hline hfinite
  apply LinearEquiv.ext
  intro x
  have h := congrArg (fun t : V ≃ₗ[K] V => t (g x)) he
  simpa only [LinearEquiv.mul_apply, g.symm_apply_apply, LinearEquiv.coe_one, id_eq] using h

end Feit.FiniteOrderLineDisplacementR16
