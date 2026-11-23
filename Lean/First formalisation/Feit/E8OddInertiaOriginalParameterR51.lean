import Feit.E8OddInertiaOriginalCasesR51
import Feit.E8InvertedOriginalSplitParameterR50

/-! Same-parameter geometric-to-numerical joins for original odd inertia.
Positive prime Frobenius on a split torus is the actual p-power map.
For the E6*A2 centre, the actual rationality square and the chosen
normalizer action give the residue, rather than assuming a split/nonsplit
numerical conclusion. Identification of these two central actions with
the two root-datum cosets is a separate precise structural application. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8OddInertiaOriginalParameterR51
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {D : Type*} [Group D]

theorem original_prime_field_fixed (sigma : MulAut D) (t : D)
    (p m : ℕ) (ht : orderOf t = m) (hp : p % m = 1)
    (hsigma : sigma t = t ^ p) : sigma t = t := by
  rw [hsigma, ← pow_mod_orderOf t p, ht, hp, pow_one]

theorem original_prime_split_standardization (sigma : MulAut D)
    (p f m : ℕ) (s : fixedSubgroup (sigma ^ f))
    (t : D) (ht : orderOf t = m) (hp : p % m = 1)
    (hsigma : sigma t = t ^ p) (x : D) (hx : x * (s : D) * x⁻¹ = t)
    (hLang : Function.Surjective (lang (centralizerFrobenius (sigma ^ f) s))) :
    sigma t = t ∧
      ∃ u : fixedSubgroup (sigma ^ f), (u : D) * (s : D) * (u : D)⁻¹ = t := by
  have hfix := original_prime_field_fixed sigma t p m ht hp hsigma
  have hall : ∀ k : ℕ, (sigma ^ k) t = t := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hfix]
  have hfixed := hall f
  obtain ⟨u, hu⟩ := E8InvertedOriginalInitialReductionR50.original_rational_conjugacy
    (sigma ^ f) s ⟨t, hfixed⟩ x hx hLang
  exact ⟨hfix, u, congrArg Subtype.val hu⟩

theorem original_split_centre_residue (a : MulAut D) (s : D) (q : ℕ)
    (hs : orderOf s = 3) (ha : a s = s) (hF : a (s ^ q) = s) :
    q % 3 = 1 := by
  have hfin : IsOfFinOrder s := orderOf_pos_iff.mp (by omega)
  rw [map_pow, ha] at hF
  have h := hfin.pow_inj_mod.mp (hF.trans (pow_one s).symm)
  simpa only [hs] using h

theorem original_nonsplit_centre_residue (a : MulAut D) (s : D) (q : ℕ)
    (hs : orderOf s = 3) (ha : a s = s⁻¹) (hF : a (s ^ q) = s) :
    q % 3 = 2 := by
  have hfin : IsOfFinOrder s := orderOf_pos_iff.mp (by omega)
  have hs3 : s ^ 3 = 1 := by simpa only [hs] using pow_orderOf_eq_one s
  have hs2 : s ^ 2 = s⁻¹ :=
    eq_inv_of_mul_eq_one_left ((pow_succ s 2).symm.trans hs3)
  rw [map_pow, ha] at hF
  have hp : s ^ q = s⁻¹ := by
    simpa only [inv_pow, inv_inv] using congrArg (fun z : D => z⁻¹) hF
  have h := hfin.pow_inj_mod.mp (hp.trans hs2.symm)
  simpa only [hs] using h

end Feit.E8OddInertiaOriginalParameterR51
