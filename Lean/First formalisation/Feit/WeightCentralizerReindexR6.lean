import Feit.SpecialLinearWeightBlocksR6

/-! Simultaneous row and column reindexing gives actual GL and SL centralizer
isomorphisms over every commutative coefficient ring. The weight compatibility
and all matrix-entry and base-change formulas are proved literally. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.WeightCentralizerReindexR6
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (e : I ≃ J) (w : I → ℤ) (v : J → ℤ) (hw : ∀ i,v (e i)=w i)
  (A : Type*) [CommRing A]

def linearEquiv : GeneralLinearGroup I A ≃* GeneralLinearGroup J A :=
  Units.mapEquiv (Matrix.reindexRingEquiv A e).toMulEquiv

theorem linearEquiv_entry (g : GeneralLinearGroup I A) (i j : J) :
    (linearEquiv e A g).val i j=g.val (e.symm i) (e.symm j) := rfl

theorem linearEquiv_det (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.det (linearEquiv e A g)=GeneralLinearGroup.det g := by
  apply Units.ext
  exact Matrix.det_reindex_self e g.val

def specialEquiv : SpecialLinearGroup I A ≃* SpecialLinearGroup J A where
  toFun g := ⟨Matrix.reindex e e g.val,(Matrix.det_reindex_self e g.val).trans g.property⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm g.val,
    (Matrix.det_reindex_self e.symm g.val).trans g.property⟩
  left_inv g := by
    apply Subtype.ext
    exact (Matrix.reindex e e).symm_apply_apply g.val
  right_inv g := by
    apply Subtype.ext
    exact (Matrix.reindex e e).apply_symm_apply g.val
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (Matrix.reindexRingEquiv A e) g.val h.val

theorem specialEquiv_entry (g : SpecialLinearGroup I A) (i j : J) :
    (specialEquiv e A g).val i j=g.val (e.symm i) (e.symm j) := rfl

theorem specialEquiv_toGL (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (specialEquiv e A g)=linearEquiv e A (SpecialLinearGroup.toGL g) :=
  Units.ext rfl

include hw in
omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem inverse_weights (j : J) : w (e.symm j)=v j := by
  simpa only [Equiv.apply_symm_apply] using (hw (e.symm j)).symm

include hw in
theorem linearEquiv_mem (g : GeneralLinearGroup I A) :
    linearEquiv e A g∈centralizer J v A ↔ g∈centralizer I w A := by
  rw [mem_centralizer,mem_centralizer]
  constructor
  · intro h i j hij
    have hv : v (e i)≠v (e j) := by simpa only [hw] using hij
    simpa only [linearEquiv_entry,Equiv.symm_apply_apply] using h (e i) (e j) hv
  · intro h i j hij
    apply h (e.symm i) (e.symm j)
    simpa only [inverse_weights e w v hw] using hij

def centralizerEquiv : centralizer I w A ≃* centralizer J v A where
  toFun g := ⟨linearEquiv e A g.val,(linearEquiv_mem e w v hw A g.val).mpr g.property⟩
  invFun g := ⟨(linearEquiv e A).symm g.val,by
    apply (linearEquiv_mem e w v hw A _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((linearEquiv e A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((linearEquiv e A).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (linearEquiv e A) g.val h.val)

theorem centralizerEquiv_entry (g : centralizer I w A) (i j : J) :
    (centralizerEquiv e w v hw A g).val.val i j=g.val.val (e.symm i) (e.symm j) := rfl

def specialCentralizerEquiv : specialCentralizer I w A ≃* specialCentralizer J v A where
  toFun g := ⟨specialEquiv e A g.val,by
    change SpecialLinearGroup.toGL (specialEquiv e A g.val)∈centralizer J v A
    rw [specialEquiv_toGL]
    exact (linearEquiv_mem e w v hw A _).mpr g.property⟩
  invFun g := ⟨(specialEquiv e A).symm g.val,by
    apply (mem_specialCentralizer I w A _).mpr
    intro i j hij
    have hv : v (e i)≠v (e j) := by simpa only [hw] using hij
    exact (mem_specialCentralizer J v A g.val).mp g.property (e i) (e j) hv⟩
  left_inv g := Subtype.ext ((specialEquiv e A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((specialEquiv e A).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (specialEquiv e A) g.val h.val)

theorem specialCentralizerEquiv_entry (g : specialCentralizer I w A) (i j : J) :
    (specialCentralizerEquiv e w v hw A g).val.val i j=g.val.val (e.symm i) (e.symm j) := rfl

include hw in
theorem coordinates_reindex :
    linearEquiv e (LaurentPolynomial A) (coordinates I w A)=coordinates J v A := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Matrix.diagonal (fun x => (LaurentPolynomial.T (w x) : LaurentPolynomial A)) (e.symm i) (e.symm j)=
    Matrix.diagonal (fun x => (LaurentPolynomial.T (v x) : LaurentPolynomial A)) i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,inverse_weights e w v hw]
  · have he : e.symm i≠e.symm j := fun h => hij (e.symm.injective h)
    simp only [Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ hij]

variable {A} {B : Type*} [CommRing B]

theorem linearEquiv_natural (f : A →+* B) (g : GeneralLinearGroup I A) :
    linearEquiv e B (GeneralLinearGroup.map f g)=
      GeneralLinearGroup.map f (linearEquiv e A g) := Units.ext rfl

theorem specialEquiv_natural (f : A →+* B) (g : SpecialLinearGroup I A) :
    specialEquiv e B (SpecialLinearGroup.map f g)=
      SpecialLinearGroup.map f (specialEquiv e A g) := Subtype.ext rfl

theorem centralizerEquiv_natural (f : A →+* B) (g : centralizer I w A) :
    centralizerEquiv e w v hw B (GeneralLinearWeightCentralizerR6.map I w f g)=
      GeneralLinearWeightCentralizerR6.map J v f (centralizerEquiv e w v hw A g) :=
  Subtype.ext (linearEquiv_natural e f g.val)

theorem specialCentralizerEquiv_natural (f : A →+* B) (g : specialCentralizer I w A) :
    specialCentralizerEquiv e w v hw B (specialMap I w f g)=
      specialMap J v f (specialCentralizerEquiv e w v hw A g) :=
  Subtype.ext (specialEquiv_natural e f g.val)

end Feit.WeightCentralizerReindexR6
