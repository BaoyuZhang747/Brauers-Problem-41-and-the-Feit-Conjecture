import Feit.ReeNonidentityPopulationR55

/-! Apply the published isogeny action to the SAME order-three Ree series.
Taylor's transported character is precomposition with the inverse finite
automorphism. His dual parameter is also the inverse dual image. Applying
that equivalence at the positive dual image yields the positive domain
action needed by the retained three-row consumer.

The source contract is restricted to the fixed original Ree group, its dual
fixed-point group, and their compatible positive isogenies. It constructs no
inhabitant for arbitrary carriers. The coefficient-Galois series assertion
remains explicit: the manuscript's separate toral argument is not promoted
to a published input here. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeG5OriginalTaylorApplicationR57
open ReeNonidentityPopulationR55 CyclicAutomorphismAmbient

section Series
variable {S Dual : Type} [Group S] [Finite S] [Group Dual]

/-- The same actual order-three class and the restricted Taylor 7.2 law.
Conjugacy is in the finite dual group. In characteristic two, the indicated
order-three parameters are semisimple. No row-fixedness is a source field. -/
structure OrderThreeSeriesInput (phi : MulAut S) (dualPhi : MulAut Dual)
    (series : Dual → Irr S → Prop) (s : Dual) : Prop where
  order : orderOf s = 3
  unique_class : ∀ t : Dual, orderOf t = 3 → IsConj t s
  conjugacy : ∀ t u : Dual, IsConj t u → ∀ chi, series t chi ↔ series u chi
  transport : ∀ t : Dual, orderOf t = 3 → ∀ chi : Irr S,
    series t chi ↔ series (dualPhi.symm t) (Irr.domainConjugate phi.symm chi)

/-- Native direction conversion followed by the actual rational-class identity. -/
theorem domain_series (phi : MulAut S) (dualPhi : MulAut Dual)
    (series : Dual → Irr S → Prop) (s : Dual)
    (H : OrderThreeSeriesInput phi dualPhi series s)
    (chi : Irr S) (hchi : series s chi) :
    series s (Irr.domainConjugate phi chi) := by
  have ho : orderOf (dualPhi s) = 3 := (dualPhi.orderOf_eq s).trans H.order
  have hc : Irr.domainConjugate phi.symm (Irr.domainConjugate phi chi) = chi := by
    ext g
    simp only [Irr.domainConjugate_apply, MulEquiv.apply_symm_apply]
  have ht : series (dualPhi s) (Irr.domainConjugate phi chi) :=
    (H.transport (dualPhi s) ho (Irr.domainConjugate phi chi)).mpr (by
      simpa only [MulEquiv.symm_apply_apply, hc] using hchi)
  exact (H.conjugacy (dualPhi s) s (H.unique_class (dualPhi s) ho) _).mp ht

/-- Retain the actual three rows and their coefficient-series input; supply
only the derived positive-domain law to the existing exact dictionary. -/
def dictionary (phi : MulAut S) (dualPhi : MulAut Dual)
    (series : Dual → Irr S → Prop) (s : Dual)
    (H : OrderThreeSeriesInput phi dualPhi series s)
    (Q index : ℕ) (hB : BrauerRealisationInput S)
    (row : Fin 3 → Irr S) (hrow : ∀ i, series s (row i))
    (hexhaustive : ∀ chi, series s chi → ∃ i, row i = chi)
    (hdegree : ∀ i, (row i).degree = g5Degree Q index i)
    (hcoefficient : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) i,
      series s (Irr.galoisConjugate hB sigma (row i))) :
    G5Dictionary phi Q index hB where
  inSeries := series s
  row := row
  row_mem := hrow
  exhaustive := hexhaustive
  degree := hdegree
  coefficient_series := hcoefficient
  domain_series := fun i => domain_series phi dualPhi series s H (row i) (hrow i)

end Series

section Original
variable {S Dual : Type} [Group S] [Fintype S] [Nontrivial S] [Group Dual]

/-- The same prescribed character, with its full original stabilizer. -/
theorem original_g5 (phi : MulAut S) (dualPhi : MulAut Dual)
    (series : Dual → Irr S → Prop) (s : Dual)
    (H : OrderThreeSeriesInput phi dualPhi series s)
    (r : ℕ) (hr : Odd r) (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (Q index : ℕ) (hQ : 8 ≤ Q) (hi : 0 < index)
    (hB : BrauerRealisationInput S)
    (row : Fin 3 → Irr S) (hrow : ∀ i, series s (row i))
    (hexhaustive : ∀ chi, series s chi → ∃ i, row i = chi)
    (hdegree : ∀ i, (row i).degree = g5Degree Q index i)
    (hcoefficient : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) i,
      series s (Irr.galoisConjugate hB sigma (row i)))
    (hAmbient : BrauerRealisationInput (Ambient phi))
    (chi : Irr S) (hchi : series s chi) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) :=
  g5_prescribed_relation phi r hr A Q index hQ hi hB
    (dictionary phi dualPhi series s H Q index hB row hrow hexhaustive hdegree
      hcoefficient) hAmbient chi hchi

end Original
end Feit.ReeG5OriginalTaylorApplicationR57
