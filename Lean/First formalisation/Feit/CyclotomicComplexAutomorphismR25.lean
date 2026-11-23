import Feit.QuotientCharacterCommonReturnR11
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A prescribed automorphism of the actual cyclotomic closure extends to
the complex numbers. One extension agrees on the entire closure, so it may
be used simultaneously for every character value. No continuity or
canonical choice of the extension is asserted. -/
noncomputable section
namespace Feit.CyclotomicComplexAutomorphismR25

theorem exists_extension
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    ∃ gamma : ℂ ≃+* ℂ,
      ∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' cyclotomicClosure ℂ
  let A : Subalgebra cyclotomicClosure ℂ :=
    Algebra.adjoin cyclotomicClosure (Set.range x)
  let b : MvPolynomial ι cyclotomicClosure ≃ₐ[cyclotomicClosure] A :=
    hx.1.aevalEquiv
  let e : A ≃+* A := b.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv ι sigma.toRingEquiv).trans b.toRingEquiv)
  have he (z : cyclotomicClosure) :
      e (algebraMap cyclotomicClosure A z) =
        algebraMap cyclotomicClosure A (sigma z) := by
    change b (MvPolynomial.map sigma.toRingHom
      (b.symm (algebraMap cyclotomicClosure A z))) = _
    rw [b.symm.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    exact b.commutes (sigma z)
  letI : IsAlgClosure A ℂ := {
    isAlgClosed := inferInstance
    isAlgebraic := hx.isAlgebraic }
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, ?_⟩
  intro z
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e
    (algebraMap cyclotomicClosure A z)
  rw [he] at h
  exact h

end Feit.CyclotomicComplexAutomorphismR25
