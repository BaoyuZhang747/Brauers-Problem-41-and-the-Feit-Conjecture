import Feit.TypeABlockMatrixRootsR8
import Feit.SpecialLinearStrictGeneralLinearActionR8
import Feit.TypeAOrderedDualRadicalsR10

/-! WORK ONLY. Literal root subgroups in the ordered strict kernels. The
criterion is the ordered inequality w j < w i, not equality of weight
fibres. It is proved on actual transvection matrices over every coefficient
ring. A common-Levi frame conjugates these same strict points into themselves.
The projective image uses the same transvection label on the dual side.
No root-group generation, algebraic subgroup recognition, source875 series
interpretation or BDR/cohomology comparison is asserted. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedStrictRootsR10
open TypeABlockMatrixRootsR8 SpecialLinearStrictPolynomialR8
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
variable (I A : Type) [Fintype I] [DecidableEq I] [CommRing A]

def strictPointGroup (w : I → ℤ) : Subgroup (SpecialLinearGroup I A) :=
  (underlying I w A).range

theorem root_mem_iff (w : I → ℤ) (i j : I) (hij : i≠j) (x : A) :
    rootHom I A i j hij (Multiplicative.ofAdd x) ∈ strictPointGroup I A w ↔
      w j<w i ∨ x=0 := by
  constructor
  · rintro ⟨g,hg⟩
    by_cases hw : w j<w i
    · exact Or.inl hw
    · right
      have hk := kernel_entry I w A g i j (le_of_not_gt hw)
      have he := congrArg (fun s : SpecialLinearGroup I A=>s.val i j) hg
      have hz := he.symm.trans hk
      simpa [rootHom,SpecialLinearGroup.transvection,Matrix.transvection,
        Matrix.one_apply,Matrix.single_apply,hij] using hz
  · rintro (hw | rfl)
    · refine ⟨ofEntries I w A (rootHom I A i j hij (Multiplicative.ofAdd x)) ?_,rfl⟩
      intro a b hab
      have hn : ¬(i=a ∧ j=b) := by
        rintro ⟨rfl,rfl⟩
        exact (not_lt_of_ge hab) hw
      simp [rootHom,SpecialLinearGroup.transvection,Matrix.transvection,
        Matrix.single_apply,hn]
    · simpa only [show Multiplicative.ofAdd (0 : A)=1 from rfl,map_one] using
        (strictPointGroup I A w).one_mem

/-- The entire actual additive root subgroup lies in the strict radical
exactly for a positive ordered root. -/
theorem root_range_le_iff [Nontrivial A] (w : I → ℤ) (i j : I) (hij : i≠j) :
    (rootHom I A i j hij).range ≤ strictPointGroup I A w ↔ w j<w i := by
  constructor
  · intro h
    have hm := h (show rootHom I A i j hij (Multiplicative.ofAdd (1 : A)) ∈
      (rootHom I A i j hij).range from ⟨_,rfl⟩)
    exact ((root_mem_iff I A w i j hij 1).mp hm).resolve_right one_ne_zero
  · intro hw g hg
    rcases hg with ⟨x,rfl⟩
    exact (root_mem_iff I A w i j hij x.toAdd).mpr (Or.inl hw)

theorem conjugation_mem (w : I → ℤ)
    (H : GeneralLinearWeightCentralizerR6.centralizer I w A)
    (g : SpecialLinearGroup I A) (hg : g ∈ strictPointGroup I A w) :
    SpecialLinearConjugateCoordinatesR7.conjugation I A H.val g ∈
      strictPointGroup I A w := by
  rcases hg with ⟨u,rfl⟩
  exact ⟨SpecialLinearStrictGeneralLinearActionR8.transform I w A H u,
    SpecialLinearStrictGeneralLinearActionR8.transform_val I w A H u⟩

theorem conjugated_root_mem (w : I → ℤ)
    (H : GeneralLinearWeightCentralizerR6.centralizer I w A)
    (i j : I) (hij : i≠j) (hw : w j<w i) (x : A) :
    SpecialLinearConjugateCoordinatesR7.conjugation I A H.val
      (rootHom I A i j hij (Multiplicative.ofAdd x)) ∈ strictPointGroup I A w :=
  conjugation_mem I A w H _ ((root_mem_iff I A w i j hij x).mpr (Or.inl hw))

variable (L : Type) [Field L]

theorem projective_of_strict (w : I → ℤ) (g : SpecialLinearGroup I L)
    (hg : g ∈ strictPointGroup I L w) :
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL g) ∈
      TypeAOrderedDualRadicalsR10.projectiveStrict I L w := by
  rcases hg with ⟨u,rfl⟩
  refine ⟨specialInclusion I w L u.val,?_,rfl⟩
  change GeneralLinearWeightedTriangularR6.projection I w L
    (specialInclusion I w L u.val)=1
  rw [←projection_toGL,u.property,map_one]

theorem projective_root_mem (w : I → ℤ) (i j : I) (hij : i≠j)
    (hw : w j<w i) (x : L) :
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd x))) ∈
        TypeAOrderedDualRadicalsR10.projectiveStrict I L w :=
  projective_of_strict I L w _ ((root_mem_iff I L w i j hij x).mpr (Or.inl hw))

variable (J : Type) [DecidableEq J]

/-- A root in one specified product factor, with every other factor one. -/
def rootTuple (a : J) (i j : I) (hij : i≠j) (x : A) : J → SpecialLinearGroup I A :=
  fun q=>if q=a then rootHom I A i j hij (Multiplicative.ofAdd x) else 1

theorem rootTuple_mem_iff (w : J → I → ℤ) (a : J) (i j : I) (hij : i≠j) (x : A) :
    (∀q, rootTuple I A J a i j hij x q ∈ strictPointGroup I A (w q)) ↔
      w a j<w a i ∨ x=0 := by
  constructor
  · intro h
    apply (root_mem_iff I A (w a) i j hij x).mp
    simpa only [rootTuple,if_pos rfl,ite_true] using h a
  · intro h q
    by_cases hq : q=a
    · subst q
      simpa only [rootTuple,if_pos rfl,ite_true] using (root_mem_iff I A (w a) i j hij x).mpr h
    · simpa only [rootTuple,if_neg hq] using (strictPointGroup I A (w q)).one_mem

theorem projective_rootTuple_mem (w : J → I → ℤ) (a : J) (i j : I) (hij : i≠j)
    (hw : w a j<w a i) (x : L) :
    (fun q=>ProjGenLinGroup.mk (SpecialLinearGroup.toGL
      (rootTuple I L J a i j hij x q))) ∈
        TypeAOrderedDualRadicalsR10.productStrict I L J w := by
  intro q
  exact projective_of_strict I L (w q) _
    (((rootTuple_mem_iff I L J w a i j hij x).mpr (Or.inl hw)) q)

end Feit.TypeAOrderedStrictRootsR10
