import Feit.IrrGaloisActions
import Feit.E8CubicOriginalIntegralNormR51
import Feit.OrdinaryCharacterIntegralValues
import Feit.CosetConjugacyAverageR12

/-! Construct the original natural-valued eta on the SAME norm classes.
The class equivalence is the precise geometric Shintani input. The values
are determined from the original X and its cubic phase, not from a chosen
class function or character-theoretic Shintani descent. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalClassEtaR51
open CosetConjugacyAverageR12

theorem exists_original_norm_class_eta
    {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (X : Irr A) (g : A) {Q : Type*}
    (e : MulAction.orbitRel.Quotient N (Coset N g) ≃ Q)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)
    (hphase : ∀ h : Coset N g, ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma zeta = zeta → ∃ b : cyclotomicClosure,
        b ^ 3 = 1 ∧ sigma (X.closureValue h.val) = b * X.closureValue h.val) :
    ∃ eta : Q → ℕ, ∀ h : Coset N g,
      X h.val * star (X h.val) =
        (eta (e (Quotient.mk'' h)) : ℂ) := by
  classical
  have hnat (h : Coset N g) : ∃ n : ℕ, X h.val * star (X h.val) = (n : ℂ) := by
    simpa only [Irr.closureValue_coe] using
      E8CubicOriginalIntegralNormR51.original_integral_norm_nat
        (X.closureValue h.val) zeta hzeta
        (by simpa only [Irr.closureValue_coe] using X.value_isIntegral h.val)
        (hphase h)
  let eta (q : Q) : ℕ := (hnat (e.symm q).out).choose
  refine ⟨eta, ?_⟩
  intro h
  let q : MulAction.orbitRel.Quotient N (Coset N g) := Quotient.mk'' h
  have hr : (Quotient.mk'' q.out : MulAction.orbitRel.Quotient N (Coset N g)) = q :=
    Quotient.out_eq' q
  obtain ⟨n, hn⟩ : ∃ n : N, n • q.out = h := Quotient.exact hr.symm
  have hv : X h.val = X q.out.val := by
    rw [← hn, smul_val, Irr.apply_conj]
  have he : (e.symm (e q)).out = q.out := congrArg Quotient.out (e.symm_apply_apply q)
  change X h.val * star (X h.val) = ((hnat (e.symm (e q)).out).choose : ℂ)
  rw [he, hv]
  exact (hnat q.out).choose_spec

end Feit.E8CubicOriginalClassEtaR51
