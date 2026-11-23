import Feit.SpectralMultiplicityCommonLevelR8
import Feit.ScalarLabelProjectiveCentralizerR6

/-! Construct original scalar-orbit labels from an actual finite invariant
multiset lying in one fixed torus. Multiplicity is encoded by a literal
single-row Young diagram. The source index is matched eigenvalue by eigenvalue,
and its diagonal matrix is the given matrix after actual coordinate reindexing.
This is not yet a rational-conjugacy classification. -/
noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpectralMultiplicityScalarLabelsR8
open ProjectiveDiagonalCentralizerR6 FiniteTorusCharacterFourierR3
open SourceScalarDualOrbitsR5 ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6

/-- A fixed, literal diagram encoding a nonnegative multiplicity. -/
def multiplicityDiagram (m : ℕ) : YoungDiagram where
  cells := Finset.range 1 ×ˢ Finset.range m
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨hxi,hyj⟩ h
    simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at h ⊢
    exact ⟨hxi.trans_lt h.1,hyj.trans_lt h.2⟩

@[simp] theorem multiplicityDiagram_card (m : ℕ) : (multiplicityDiagram m).card=m := by
  change (Finset.range 1 ×ˢ Finset.range m).card=m
  simp

section PointLabels
variable {X : Type*} [Finite X]
local instance allPointFintype : Fintype X := Fintype.ofFinite _

private def labelsOfTotal (f : Equiv.Perm X)
    (P : X→YoungDiagram) (hP : ∀x,P (f x)=P x) (n : ℕ)
    (hn : ∑x:X,(P x).card=n) : FinitePointPartitionLabelsR6.Labels f n := by
  subst n
  exact FinitePointPartitionLabelsR6.labels f P hP

private theorem points_labelsOfTotal (f : Equiv.Perm X)
    (P : X→YoungDiagram) (hP : ∀x,P (f x)=P x) (n : ℕ)
    (hn : ∑x:X,(P x).card=n) :
    FinitePointPartitionLabelsR6.points f (labelsOfTotal f P hP n hn)=P := by
  subst n
  exact FinitePointPartitionLabelsR6.points_labels f P hP
end PointLabels

variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I]
  (phi : MulAut Lˣ) (lam : I→Lˣ) (d : ℕ) [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

variable (hmu : ∀x,multiplicity L I lam (phi x)=multiplicity L I lam x)
  (hlevel : ∀i,lam i∈fixedTorus phi d)

def torusEigenvalue (i : I) : fixedTorus phi d := ⟨lam i,hlevel i⟩

def pointDiagram (x : fixedTorus phi d) : YoungDiagram :=
  multiplicityDiagram (multiplicity L I lam x.val)

include hmu in
theorem pointDiagram_invariant (x : fixedTorus phi d) :
    pointDiagram L I phi lam d (torusAutomorphism phi d x)=pointDiagram L I phi lam d x := by
  change multiplicityDiagram (multiplicity L I lam (phi x.val))=_
  rw [hmu]
  rfl

include hlevel in
theorem pointDiagram_total :
    ∑x:fixedTorus phi d,(pointDiagram L I phi lam d x).card=Fintype.card I := by
  simp only [pointDiagram,multiplicityDiagram_card]
  have hf (x : fixedTorus phi d) :
      multiplicity L I lam x.val=Fintype.card {i:I // torusEigenvalue L I phi lam d hlevel i=x} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i =>
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  simp_rw [hf]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (torusEigenvalue L I phi lam d hlevel))

def labels (hmu : ∀x,multiplicity L I lam (phi x)=multiplicity L I lam x)
    (hlevel : ∀i,lam i∈fixedTorus phi d) : ScalarLabels L phi d (Fintype.card I) :=
  labelsOfTotal (torusAutomorphism phi d).toEquiv (pointDiagram L I phi lam d)
    (pointDiagram_invariant L I phi lam d hmu) (Fintype.card I)
    (pointDiagram_total L I phi lam d hlevel)

theorem labels_weight (x : Lˣ) :
    weight L phi d (Fintype.card I) (labels L I phi lam d hmu hlevel) x=
      multiplicity L I lam x := by
  by_cases hx : x∈fixedTorus phi d
  · change (pointLabel L phi d _ (labels L I phi lam d hmu hlevel) x).card=_
    rw [pointLabel_apply L phi d _ _ ⟨x,hx⟩]
    unfold labels
    rw [points_labelsOfTotal]
    exact multiplicityDiagram_card _
  · have hz : IsEmpty {i:I // lam i=x} := ⟨fun i => hx (i.property ▸ hlevel i.val)⟩
    letI := hz
    unfold weight
    rw [pointLabel_outside L phi d _ _ x hx]
    change 0=Fintype.card {i:I // lam i=x}
    rw [Fintype.card_eq_zero]

def indexEquiv : ScalarLabelProjectiveCentralizerR6.Index L phi d (Fintype.card I)
    (labels L I phi lam d hmu hlevel) ≃ I :=
  Equiv.ofFiberEquiv (fun x:Lˣ => Fintype.equivOfCardEq
    ((ScalarLabelProjectiveCentralizerR6.multiplicity_eq L phi d (Fintype.card I)
      (labels L I phi lam d hmu hlevel) x).trans (labels_weight L I phi lam d hmu hlevel x)))

theorem indexEquiv_eigenvalue (i : ScalarLabelProjectiveCentralizerR6.Index L phi d
    (Fintype.card I) (labels L I phi lam d hmu hlevel)) :
    lam (indexEquiv L I phi lam d hmu hlevel i)=
      ScalarLabelProjectiveCentralizerR6.eigenvalue L phi d (Fintype.card I)
        (labels L I phi lam d hmu hlevel) i := Equiv.ofFiberEquiv_map _ i

theorem matrix_reindex :
    Units.mapEquiv (Matrix.reindexRingEquiv L (indexEquiv L I phi lam d hmu hlevel)).toMulEquiv
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d (Fintype.card I)
        (labels L I phi lam d hmu hlevel))=diagonalUnit L I lam := by
  apply Units.ext
  ext i j
  have hi := indexEquiv_eigenvalue L I phi lam d hmu hlevel
    ((indexEquiv L I phi lam d hmu hlevel).symm i)
  simp only [Equiv.apply_symm_apply] at hi
  change (Matrix.diagonal (fun a =>
      (ScalarLabelProjectiveCentralizerR6.eigenvalue L phi d (Fintype.card I)
        (labels L I phi lam d hmu hlevel) a:L)))
    ((indexEquiv L I phi lam d hmu hlevel).symm i)
    ((indexEquiv L I phi lam d hmu hlevel).symm j)=
      (Matrix.diagonal (fun a => (lam a:L))) i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,hi]
  · simp only [Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ ((indexEquiv L I phi lam d hmu hlevel).symm.injective.ne hij)]

end Feit.SpectralMultiplicityScalarLabelsR8
