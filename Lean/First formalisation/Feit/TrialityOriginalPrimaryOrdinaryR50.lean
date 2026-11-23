import Feit.TrialityNontoralOriginalNormalizerMatchedR50

/-! The original ordinary operator on the literal primary normal copies.
The two lower pullbacks are undone in the original Levi before evaluating R.
Thus the primary series and selected signed equation come from the SAME
original series/theta/R, rather than independent primary choices. This is
coordinate transport only: original ordinary/radical cohomology and geometric
source interpretation remain separate. The final caller supplies the lower
equivalence constructed by the actual original normalizer theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalPrimaryOrdinaryR50
open CyclicAutomorphismAmbient VirtualFiberProduct CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityPrimaryFiniteLeviLocalR48
open TrialityOriginalFullRealizationR48

variable {S L : Type} [Group S] [Fintype S] [Group L] [Finite L]
  (psi : MulAut S) (H : Subgroup (Ambient psi))
  (E : Subgroup (Ambient psi ⧸ normal psi))
  (eLower : (normal psi).subgroupOf H ≃* L)

def originalLabel
    (beta : Irr ((actualNormal (normal psi) E).subgroupOf
      (actualLower (normal psi) H E))) : Irr L :=
  pullbackIrr eLower.symm
    (pullbackIrr (lowerNormalOriginal (normal psi) H E).symm beta)

def primarySeries (series : Set (Irr L)) :
    Set (Irr ((actualNormal (normal psi) E).subgroupOf
      (actualLower (normal psi) H E))) :=
  {beta | originalLabel psi H E eLower beta ∈ series}

def originalPoint (n : actualNormal (normal psi) E) : S :=
  (normalEquiv psi).symm
    (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage (normal psi) E) n)

def ordinary (R : (L → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (S → cyclotomicClosure))
    (beta : Irr ((actualNormal (normal psi) E).subgroupOf
      (actualLower (normal psi) H E))) : actualNormal (normal psi) E → ℂ :=
  fun n => (R (originalLabel psi H E eLower beta).closureValue
    (originalPoint psi E n) : ℂ)

theorem original_selected_label (theta : Irr L) :
    originalLabel psi H E eLower
      (pullbackIrr (lowerNormalOriginal (normal psi) H E)
        (pullbackIrr eLower theta))=theta := by
  apply Irr.ext
  intro l
  simp only [originalLabel,pullbackIrr_apply,MulEquiv.apply_symm_apply]

theorem original_selected_series (series : Set (Irr L))
    (theta : Irr L) (htheta : theta ∈ series) :
    pullbackIrr (lowerNormalOriginal (normal psi) H E)
      (pullbackIrr eLower theta) ∈ primarySeries psi H E eLower series := by
  change originalLabel psi H E eLower _ ∈ series
  rw [original_selected_label]
  exact htheta

theorem original_upper_value (chi : Irr S) (n : actualNormal (normal psi) E) :
    normalCharacter (normal psi) (originalCharacter psi chi)
      (actualUpper (normal psi) E) (le_quotientPreimage (normal psi) E) n=
      chi (originalPoint psi E n) := by
  rw [CharacterExtensions.normalCharacter_apply]
  exact pullbackIrr_apply (normalEquiv psi).symm chi _

theorem original_selected_ordinary
    (R : (L → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (chi : Irr S) (theta : Irr L) (sign : ℕ)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ)) :
    ordinary psi H E eLower R
      (pullbackIrr (lowerNormalOriginal (normal psi) H E) (pullbackIrr eLower theta))=
      fun n => (-1 : ℂ)^sign * normalCharacter (normal psi) (originalCharacter psi chi)
        (actualUpper (normal psi) E) (le_quotientPreimage (normal psi) E) n := by
  funext n
  simp only [ordinary,original_selected_label,original_upper_value]
  have hn : chi (originalPoint psi E n)=
      (-1 : ℂ)^sign*(R theta.closureValue (originalPoint psi E n) : ℂ) := by
    simpa using heq (originalPoint psi E n)
  have hs : (-1 : ℂ)^sign * (-1 : ℂ)^sign=1 := by
    rw [← mul_pow]
    simp
  rw [hn,← mul_assoc,hs,one_mul]

set_option pp.maxSteps 20000 in
#check originalLabel
set_option pp.maxSteps 20000 in
#check primarySeries
set_option pp.maxSteps 20000 in
#check originalPoint
set_option pp.maxSteps 20000 in
#check ordinary
set_option pp.maxSteps 20000 in
#check original_selected_label
set_option pp.maxSteps 20000 in
#check original_selected_series
set_option pp.maxSteps 20000 in
#check original_upper_value
set_option pp.maxSteps 20000 in
#check original_selected_ordinary
end Feit.TrialityOriginalPrimaryOrdinaryR50
