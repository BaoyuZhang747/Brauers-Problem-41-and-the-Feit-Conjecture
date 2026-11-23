import Feit.RadicalAverageTranslationR14

/-! Full-to-reduced Carter averaging from actual subgroup product geometry.
The discarded factor fixes the translated original function by conjugation
into its given invariance subgroup; no transport equality is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalThetaReductionR14
open RadicalAverageProductCompositionR14 RadicalAverageTranslationR14

variable {K G M : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup M] [Module K M]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem average_fixed (H : Subgroup G) (f : G → M)
    (hf : ∀ u : H, ∀ x, f ((u : G) * x) = f x)
    (hcard : (Nat.card H : K) ≠ 0) : average (K := K) H f = f := by
  funext x
  rw [average_apply]
  have hs : (∑ u : H, f ((u : G)⁻¹ * x)) = (Nat.card H : K) • f x := by
    calc
      _ = ∑ _u : H, f x := by
        apply Finset.sum_congr rfl
        intro u _
        simpa only [Subgroup.coe_inv] using hf (u⁻¹) x
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ,
          Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  rw [hs, inv_smul_smul₀ hcard]

theorem translate_left_invariant (D U₀ : Subgroup G) (n : G)
    (hconj : D.map (MulAut.conj n⁻¹).toMonoidHom ≤ U₀)
    (f : G → M) (hf : ∀ u : U₀, ∀ x, f ((u : G) * x) = f x)
    (d : D) (x : G) :
    translate (K := K) n f ((d : G) * x) = translate (K := K) n f x := by
  let u : U₀ := ⟨(MulAut.conj n⁻¹) (d : G),
    hconj (Subgroup.mem_map_of_mem (MulAut.conj n⁻¹).toMonoidHom d.property)⟩
  have h := hf u (n⁻¹ * x)
  change f (((MulAut.conj n⁻¹) (d : G)) * (n⁻¹ * x)) = f (n⁻¹ * x) at h
  change f (n⁻¹ * ((d : G) * x)) = f (n⁻¹ * x)
  simpa only [MulAut.conj_apply, inv_inv, mul_assoc, mul_inv_cancel_left] using h

variable [CharZero K]

theorem average_translate_fixed (D U₀ : Subgroup G) (n : G)
    (hconj : D.map (MulAut.conj n⁻¹).toMonoidHom ≤ U₀)
    (f : G → M) (hf : ∀ u : U₀, ∀ x, f ((u : G) * x) = f x) :
    average (K := K) D (translate (K := K) n f) = translate (K := K) n f := by
  apply average_fixed (K := K) D (translate (K := K) n f) (translate_left_invariant (K := K) D U₀ n hconj f hf)
  exact Nat.cast_ne_zero.mpr (Nat.card_pos.ne')

theorem theta_reduction (D H W U₀ : Subgroup G) (n : G)
    (hDW : D ≤ W) (hHW : H ≤ W) (hDH : D ⊓ H = ⊥)
    (hfactor : ∀ w : W, ∃ d : D, ∃ h : H, (w : G) = (d : G) * (h : G))
    (hconj : D.map (MulAut.conj n⁻¹).toMonoidHom ≤ U₀)
    (f : G → M) (hf : ∀ u : U₀, ∀ x, f ((u : G) * x) = f x) :
    theta (K := K) W n f = theta (K := K) H n f := by
  change average (K := K) W (translate (K := K) n f) = average (K := K) H (translate (K := K) n f)
  rw [← average_comp_reverse (K := K) (M := M) D H W hDW hHW hDH hfactor]
  change average (K := K) H (average (K := K) D (translate (K := K) n f)) = average (K := K) H (translate (K := K) n f)
  rw [average_translate_fixed (K := K) D U₀ n hconj f hf]

end Feit.RadicalThetaReductionR14
