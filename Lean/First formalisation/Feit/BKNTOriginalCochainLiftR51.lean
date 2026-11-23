import Feit.DualityCochainFiniteOrderR2

/-! Lift the SAME normalized complex return cochain to Qab. Finite-order
values follow from the actual finite quotient and root-valued coboundary;
there is no renormalization or choice of a different return function. -/
noncomputable section
set_option Elab.async false
namespace Feit.BKNTOriginalCochainLiftR51
open ProjectiveCochains ProjectiveMatrixDuality

variable {J : Type*} [Group J] [Finite J]

theorem exists_same_cyclotomic_cochain
    (c : J → ℂˣ) (hc : c 1 = 1)
    (hδ : ∀ q r, IsOfFinOrder (coboundary c q r)) :
    ∃ v : J → cyclotomicClosureˣ, v 1 = 1 ∧
      ∀ q, Units.map cyclotomicClosure.subtype.toMonoidHom (v q) = c q := by
  have hmem (q : J) : (c q : ℂ) ∈ cyclotomicClosure :=
    unit_mem_cyclotomicClosure_of_isOfFinOrder (c q)
      (cochain_isOfFinOrder_of_coboundary c hc hδ q)
  let v : J → cyclotomicClosureˣ := fun q =>
    Units.mk0 ⟨(c q : ℂ), hmem q⟩ (by
      intro hz
      exact (c q).ne_zero (congrArg (fun x : cyclotomicClosure => (x : ℂ)) hz))
  have hv (q : J) : Units.map cyclotomicClosure.subtype.toMonoidHom (v q) = c q := by
    apply Units.ext
    rfl
  refine ⟨v, ?_, hv⟩
  apply Units.ext
  apply Subtype.ext
  change (c 1 : ℂ) = 1
  simp only [hc, Units.val_one]

#check exists_same_cyclotomic_cochain
end Feit.BKNTOriginalCochainLiftR51
