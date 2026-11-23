import Feit.SpecialLinearWeightBlocksR6
import Feit.ScalarLabelProjectiveCocharacterR6

/-! Balanced Laurent coordinates are actual special-linear matrices over
every commutative ring. Their literal special-linear centralizer has the
proved determinant-one block description. The source specialization retains
the original scalar-label weights. No geometric Levi or rational descent
assertion is made. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearLaurentCentralizerR6
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

theorem coordinates_det :
    (GeneralLinearWeightCentralizerR6.coordinates I w A).val.det=
      LaurentPolynomial.T (∑i,w i) := by
  change (Matrix.diagonal (fun i => (LaurentPolynomial.T (w i):LaurentPolynomial A))).det=_
  rw [Matrix.det_diagonal]
  have h (s : Finset I) : (∏ i∈s,(LaurentPolynomial.T (w i):LaurentPolynomial A))=
      LaurentPolynomial.T (∑i∈s,w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,LaurentPolynomial.T_add]
  exact h Finset.univ

def coordinates (hw : ∑i,w i=0) : SpecialLinearGroup I (LaurentPolynomial A) :=
  ⟨(GeneralLinearWeightCentralizerR6.coordinates I w A).val,by
    rw [coordinates_det,hw,LaurentPolynomial.T_zero]⟩

theorem coordinates_toGL (hw : ∑i,w i=0) :
    SpecialLinearGroup.toGL (coordinates I w A hw)=
      GeneralLinearWeightCentralizerR6.coordinates I w A := Units.ext rfl

theorem commutes_iff (hw : ∑i,w i=0) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map LaurentPolynomial.C g*coordinates I w A hw=
      coordinates I w A hw*SpecialLinearGroup.map LaurentPolynomial.C g ↔
        g∈specialCentralizer I w A := by
  rw [Subtype.ext_iff,mem_specialCentralizer]
  exact GeneralLinearWeightCentralizerR6.matrix_commutes_iff I w A g.val

theorem centralizer_comap (hw : ∑i,w i=0) :
    (Subgroup.centralizer ({coordinates I w A hw}:Set (SpecialLinearGroup I
      (LaurentPolynomial A)))).comap (SpecialLinearGroup.map LaurentPolynomial.C)=
        specialCentralizer I w A := by
  ext g
  change (∀ h∈({coordinates I w A hw}:Set (SpecialLinearGroup I (LaurentPolynomial A))),
    h*SpecialLinearGroup.map LaurentPolynomial.C g=
      SpecialLinearGroup.map LaurentPolynomial.C g*h) ↔ _
  simp only [Set.mem_singleton_iff,forall_eq]
  rw [eq_comm,commutes_iff]

def centralizerBlockEquiv (hw : ∑i,w i=0) :
    (Subgroup.centralizer ({coordinates I w A hw}:Set (SpecialLinearGroup I
      (LaurentPolynomial A)))).comap (SpecialLinearGroup.map LaurentPolynomial.C) ≃*
        SpecialFactors I w A :=
  (MulEquiv.subgroupCongr (centralizer_comap I w A hw)).trans (blockEquiv I w A)

section Source
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ScalarLabelProjectiveCocharacterR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (x : Lˣ)

def sourceCoordinates : SpecialLinearGroup (Index L phi d n lam) (LaurentPolynomial A) :=
  coordinates (Index L phi d n lam) (sourceWeights L phi d n lam x) A
    (source_weights_sum L phi d n lam x)

theorem sourceCoordinates_matrix : (sourceCoordinates A L phi d n lam x).val=
    Matrix.diagonal (fun i => LaurentPolynomial.T (sourceWeights L phi d n lam x i)) := rfl

def sourceCentralizerBlockEquiv :
    (Subgroup.centralizer ({sourceCoordinates A L phi d n lam x}:
      Set (SpecialLinearGroup (Index L phi d n lam) (LaurentPolynomial A)))).comap
        (SpecialLinearGroup.map LaurentPolynomial.C) ≃*
      SpecialFactors (Index L phi d n lam) (sourceWeights L phi d n lam x) A :=
  centralizerBlockEquiv (Index L phi d n lam) (sourceWeights L phi d n lam x) A
    (source_weights_sum L phi d n lam x)

end Source
end Feit.SpecialLinearLaurentCentralizerR6
