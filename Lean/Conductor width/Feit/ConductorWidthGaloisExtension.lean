import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Extending coefficient automorphisms to an algebraically closed field

This is the unconditional field-theoretic bridge for conductor-width Lemma 2.1.
An automorphism of a subfield extends across a transcendence basis and then
across the algebraic closure. No cyclotomic splitting-field input is used.
-/

noncomputable section

namespace Feit.ConductorWidthGalois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

/-- Every automorphism of the coefficient field extends to the algebraically
closed ambient field, without assuming that the ambient extension is algebraic. -/
theorem exists_extension (σ : K ≃+* K) :
    ∃ τ : L ≃+* L, ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  let A := Algebra.adjoin K (Set.range ((↑) : s → L))
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let t : A ≃+* A := e.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  letI : IsAlgClosure A L :=
    { isAlgClosed := inferInstance
      isAlgebraic := hs.isAlgebraic }
  let τ : L ≃+* L := IsAlgClosure.equivOfEquiv L L t
  refine ⟨τ, ?_⟩
  intro x
  have ht : t (algebraMap K A x) = algebraMap K A (σ x) := by
    change e (MvPolynomial.mapEquiv s σ (e.symm (algebraMap K A x))) = _
    rw [e.symm.commutes]
    change e (MvPolynomial.map σ (MvPolynomial.C x)) = _
    rw [MvPolynomial.map_C]
    exact e.commutes (σ x)
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L t (algebraMap K A x)
  rw [ht] at h
  simpa only [← IsScalarTower.algebraMap_apply K A L] using h

end Feit.ConductorWidthGalois
