import Feit.ClassicalBlockInnerGeometryR7

/-! Actual inner paired action from the literal relative block relation.
The primal and dual finite actions are conjugation by the SAME g and x.
Projective fixedness is used only through its actual GL lift square; its
scalar discrepancy cancels in full GL conjugation. No literature input. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalBlockRelativeInnerActionR7
open Matrix GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockInnerGeometryR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) (D : BlockDatum F L)
  (g : rationalGroup F L D false) (x : rationalDual F L D false)
  (hrel : relativeCorrespondence (F:=F) (L:=L) D g x)

include hrel in
theorem exists_pairedAction : ∃ A : PairedBlockAction F L p D,
    (∀ (lower : Bool) (y : rationalGroup F L D lower),
      (A.primalAction lower y).val=g.val*y.val*g.val⁻¹) ∧
    (∀ (lower : Bool) (y : rationalDual F L D lower),
      (A.dualAction lower y).val=x.val*y.val*x.val⁻¹) ∧
    A.exponent=0 ∧ A.coefficient=RingEquiv.refl L ∧ A.graph=false := by
  obtain ⟨w,hw,l,lstar,hl,hlstar,hg,hx⟩ := hrel
  have hwInv : ∀i j,D.weight (w.symm i)=D.weight (w.symm j) ↔D.weight i=D.weight j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (hw (w.symm i) (w.symm j)).symm
  have hblock : ∀y : MatrixGL L D.n,
      y∈centralizer (Fin D.n) D.weight L ↔g.val*y*g.val⁻¹∈centralizer (Fin D.n) D.weight L := by
    intro y
    rw [hg]
    exact (block_product_inner (Fin D.n) L D.weight w hw l hl y).symm
  have hpstable : ∀(lower : Bool) (y : MatrixGL L D.n),
      y∈rationalGroup F L D lower ↔MulAut.conj g.val y∈rationalGroup F L D lower := by
    intro lower y
    cases lower
    · exact (inner_mem_iff (rationalGroup F L D false) g.val g.property y).symm
    · change (y∈rationalGroup F L D false ∧ y∈centralizer (Fin D.n) D.weight L) ↔
        (g.val*y*g.val⁻¹∈rationalGroup F L D false ∧
          g.val*y*g.val⁻¹∈centralizer (Fin D.n) D.weight L)
      exact and_congr (inner_mem_iff _ g.val g.property y).symm (hblock y)
  have hdualblock : ∀y : PGL L D.n,
      y∈(centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk ↔
        MulAut.conj x.val y∈(centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk := by
    apply image_stable ProjGenLinGroup.mk (centralizer (Fin D.n) D.weight L)
      (MulAut.conj (lstar*permutationUnit L w.symm)) (MulAut.conj x.val)
    · intro y
      exact (block_product_inner (Fin D.n) L D.weight w.symm hwInv lstar hlstar y).symm
    · intro y
      change x.val*ProjGenLinGroup.mk y*x.val⁻¹=
        ProjGenLinGroup.mk ((lstar*permutationUnit L w.symm)*y*(lstar*permutationUnit L w.symm)⁻¹)
      rw [map_mul,map_mul,map_inv,←hx]
  have hdstable : ∀(lower : Bool) (y : PGL L D.n),
      y∈rationalDual F L D lower ↔MulAut.conj x.val y∈rationalDual F L D lower := by
    intro lower y
    cases lower
    · exact (inner_mem_iff (rationalDual F L D false) x.val x.property y).symm
    · change (y∈rationalDual F L D false ∧
          y∈(centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk) ↔
        (x.val*y*x.val⁻¹∈rationalDual F L D false ∧
          x.val*y*x.val⁻¹∈(centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk)
      exact and_congr (inner_mem_iff _ x.val x.property y).symm (hdualblock y)
  let AP := fun lower => InductionEquivariance.restrictAut (rationalGroup F L D lower)
    (MulAut.conj g.val) (hpstable lower)
  let AD := fun lower => InductionEquivariance.restrictAut (rationalDual F L D lower)
    (MulAut.conj x.val) (hdstable lower)
  let A : PairedBlockAction F L p D := {
    exponent := 0
    coefficient := RingEquiv.refl L
    powerEquation := by intro y; simp
    permutation := w
    fibers := hw
    graph := false
    primalInner := l
    dualInner := lstar
    primalInner_mem := hl
    dualInner_mem := hlstar
    primal_commutes := by
      rw [matrixWord_inner,←hg]
      exact conj_commutes_of_fixed _ g.val g.property.2
    dual_commutes := by
      rw [matrixWord_inner]
      apply conj_commutes_of_projective_fixed
      have ht := x.property
      change D.projective x.val=x.val at ht
      rw [hx,D.projective_square] at ht
      exact ht
    primalAction := AP
    primal_square := by
      intro lower y
      change g.val*y.val*g.val⁻¹=matrixWord F L D l w false (RingEquiv.refl L) y.val
      rw [matrixWord_inner,←hg]
      rfl
    dualAction := AD
    dual_square := by
      intro lower y k hk
      rw [matrixWord_inner]
      change x.val*y.val*x.val⁻¹=
        ProjGenLinGroup.mk ((lstar*permutationUnit L w.symm)*k*(lstar*permutationUnit L w.symm)⁻¹)
      rw [map_mul,map_mul,map_inv,←hx,hk] }
  exact ⟨A,(by intro lower y; rfl),(by intro lower y; rfl),rfl,rfl,rfl⟩

def pairedAction : PairedBlockAction F L p D :=
  Classical.choose (exists_pairedAction F L p D g x hrel)

theorem exponent_zero : (pairedAction F L p D g x hrel).exponent=0 :=
  (Classical.choose_spec (exists_pairedAction F L p D g x hrel)).2.2.1

theorem coefficient_identity : (pairedAction F L p D g x hrel).coefficient=RingEquiv.refl L :=
  (Classical.choose_spec (exists_pairedAction F L p D g x hrel)).2.2.2.1

theorem graph_false : (pairedAction F L p D g x hrel).graph=false :=
  (Classical.choose_spec (exists_pairedAction F L p D g x hrel)).2.2.2.2

theorem primal_square (lower : Bool) (y : rationalGroup F L D lower) :
    ((pairedAction F L p D g x hrel).primalAction lower y).val=g.val*y.val*g.val⁻¹ :=
  (Classical.choose_spec (exists_pairedAction F L p D g x hrel)).1 lower y

theorem dual_square (lower : Bool) (y : rationalDual F L D lower) :
    ((pairedAction F L p D g x hrel).dualAction lower y).val=x.val*y.val*x.val⁻¹ :=
  (Classical.choose_spec (exists_pairedAction F L p D g x hrel)).2.1 lower y

theorem inverse_dual_square (lower : Bool) (s : rationalDual F L D lower) :
    (((pairedAction F L p D g x hrel).dualAction lower).symm s).val=x.val⁻¹*s.val*x.val := by
  have h := dual_square F L p D g x hrel lower
    (((pairedAction F L p D g x hrel).dualAction lower).symm s)
  rw [MulEquiv.apply_symm_apply] at h
  calc
    _=x.val⁻¹*(x.val*(((pairedAction F L p D g x hrel).dualAction lower).symm s).val*x.val⁻¹)*x.val := by group
    _=x.val⁻¹*s.val*x.val := by rw [←h]

theorem inverse_dual_semisimple (lower : Bool) (s : rationalDual F L D lower)
    (hs : semisimple F L D s.val) :
    semisimple F L D (((pairedAction F L p D g x hrel).dualAction lower).symm s).val := by
  rw [inverse_dual_square]
  exact semisimple_conjugate F L D s.val x.val hs

end Feit.ClassicalBlockRelativeInnerActionR7
