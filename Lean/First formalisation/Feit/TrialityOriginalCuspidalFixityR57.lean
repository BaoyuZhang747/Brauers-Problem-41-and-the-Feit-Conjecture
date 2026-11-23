import Feit.CommutingFixedRestrictionR12
import Feit.UniqueSelectedIrrR2

/-! The two SAME original triality cusps are fixed by the positive prime
Frobenius. Source69 supplies preservation of the actual unipotent family
and the two cusp-specific consequences of GM4.4.23, proof on printed311
(citing Carter13.9): each cusp is the unique unipotent character of its
actual degree. No injectivity of an arbitrary eight-label degree list is
assumed. The existing character-action selection theorem supplies the
pointwise fixedness needed by both R44 raw cusp consumers. The original
adjoint D4, F=tau*Fp^f, q=p^f and actual unipotent-label interpretation
remain explicit source applicability; no signed cohomology is populated. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalCuspidalFixityR57

/-- One formula supplies the positive and negative cusp fixedness fields
on the literal original fixed group, with the SAME positive field action. -/
theorem cusp_fixed
    {A : Type*} [Group A] (F Fp : A →* A)
    (hcomm : Function.Commute F Fp) (hbij : Function.Bijective Fp)
    [Finite (SkewFixedPoints.fixedSubgroup F)]
    (unipotentSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F)))
    (labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries)
    (hpreserve : ∀ chi, chi ∈ unipotentSeries →
      Irr.domainConjugate (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
        chi ∈ unipotentSeries)
    (hdegree : ∀ i : Fin 2, ∀ psi : Irr (SkewFixedPoints.fixedSubgroup F),
      psi ∈ unipotentSeries → psi.degree = (labels (Sum.inr i)).val.degree →
      psi = (labels (Sum.inr i)).val)
    (i : Fin 2) (s : SkewFixedPoints.fixedSubgroup F) :
    (labels (Sum.inr i)).val
      ((CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) s) =
      (labels (Sum.inr i)).val s := by
  apply UniqueSelectedIrrR2.domain_values_fixed
    (fun psi => psi ∈ unipotentSeries ∧ psi.degree = (labels (Sum.inr i)).val.degree)
    (labels (Sum.inr i)).val ⟨(labels (Sum.inr i)).property, rfl⟩
    (fun psi hpsi => hdegree i psi hpsi.1 hpsi.2)
    (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
    (fun psi hpsi => ⟨hpreserve psi hpsi.1,
      (Irr.degree_domainConjugate_r2 _ psi).trans hpsi.2⟩)

end Feit.TrialityOriginalCuspidalFixityR57
