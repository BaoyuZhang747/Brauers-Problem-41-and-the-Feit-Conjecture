import Feit.E6PrescribedFrobeniusValueR38
import Feit.SameRootCyclotomicLineR29
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Choose the E6 phase root and cyclic Lang value before any coefficient
automorphism. The retained primitive-line theorem supplies the actual c;
the existing cyclotomic-root lemma keeps the same chosen complex root.
No assertion that alpha belongs to the smaller field K is made. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentSelectedSeedsR46

private theorem exists_phase_root (r : ℕ) (hr : 0 < r)
    (omega : ℂ) (homega : omega ^ 6 = 1) :
    ∃ alpha : cyclotomicClosureˣ, ((alpha : cyclotomicClosure) : ℂ) ^ r = omega := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq omega hr
  obtain ⟨alpha, hAlpha⟩ := SameRootCyclotomicLineR29.exists_same_root_unit
    a omega r 6 hr (by decide) ha homega
  refine ⟨alpha, ?_⟩
  rw [hAlpha]
  exact ha

/-- The same cyclic lambda chooses both original values, and the two
appropriate periods choose roots once before all later returns. -/
theorem exists_split_twisted_seeds {L : Type*} [Group L]
    (a0 : L) (lambda : L →* ℂˣ) (ell : ℕ) (hell : 0 < ell) (h12 : 12 ∣ ell)
    (hprimitive : IsPrimitiveRoot (lambda a0 : ℂ) ell)
    (f : ℕ) (hf : 0 < f) (omega : ℂ) (homega : omega ^ 6 = 1) :
    ∃ cSplit cTwisted : L, ∃ alphaSplit alphaTwisted : cyclotomicClosureˣ,
      (lambda cSplit : ℂ) = omega ∧ (lambda cTwisted : ℂ) ^ 2 = omega ∧
      ((alphaSplit : cyclotomicClosure) : ℂ) ^ f = omega ∧
      ((alphaTwisted : cyclotomicClosure) : ℂ) ^ (2 * f) = omega ∧
      (Units.map cyclotomicClosure.subtype.toMonoidHom alphaSplit) ^ f = lambda cSplit ∧
      (Units.map cyclotomicClosure.subtype.toMonoidHom alphaTwisted) ^ (2 * f) =
        (lambda cTwisted) ^ 2 := by
  obtain ⟨cSplit,cTwisted,hSplit,hTwisted⟩ :=
    E6PrescribedFrobeniusValueR38.exists_split_and_twisted_values
      a0 lambda ell hell h12 hprimitive omega homega
  obtain ⟨alphaSplit,haSplit⟩ := exists_phase_root f hf omega homega
  obtain ⟨alphaTwisted,haTwisted⟩ := exists_phase_root (2 * f)
    (Nat.mul_pos (by decide) hf) omega homega
  refine ⟨cSplit,cTwisted,alphaSplit,alphaTwisted,hSplit,hTwisted,haSplit,haTwisted,?_,?_⟩
  · apply Units.ext
    exact haSplit.trans hSplit.symm
  · apply Units.ext
    exact haTwisted.trans hTwisted.symm

end Feit.E6UnipotentSelectedSeedsR46
