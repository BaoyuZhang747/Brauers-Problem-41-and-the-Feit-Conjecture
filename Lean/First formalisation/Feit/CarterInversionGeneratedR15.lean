import Feit.CarterGlobalLongestR15
import Feit.CarterReducedWordInversionDictionaryR15
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The literal ordered root product generates exactly the original inversion
subgroup. The root list is proved internally, so no generated-subgroup or
positive-U identification is a new geometric premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterInversionGeneratedR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem rootFactorProduct_mem_generated (l : List I)
    (x : (i : Fin l.length) → C.rootGroup (l.get i)) :
    rootFactorProduct C l x ∈ C.generatedRoots {a | a ∈ l} := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  have hle : C.rootGroup (l.get i) ≤ C.generatedRoots {a | a ∈ l} :=
    le_iSup_of_le (l.get i) (le_iSup_of_le (List.get_mem l i) le_rfl)
  exact hle (x i).property

theorem rootGroup_le_of_product_mem (l : List I) (H : Subgroup G)
    (hmem : ∀ x : (i : Fin l.length) → C.rootGroup (l.get i),
      rootFactorProduct C l x ∈ H) (a : I) (ha : a ∈ l) : C.rootGroup a ≤ H := by
  intro g hg
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  let x : (j : Fin l.length) → C.rootGroup (l.get j) := fun j =>
    if h : j = i then ⟨g, by simpa only [h, hi] using hg⟩ else 1
  have hx (j : Fin l.length) : (x j : G) = if j = i then g else 1 := by
    by_cases h : j = i <;> simp only [x, h, dite_true, dite_false, if_true, if_false,
      Subgroup.coe_one]
  have hp : rootFactorProduct C l x = g := by
    unfold rootFactorProduct
    simp_rw [hx]
    rw [List.ofFn_eq_map]
    rw [List.prod_map_eq_pow_single i _ (by intro j hj _; simp only [if_neg hj])]
    simp
  simpa only [hp] using hmem x

theorem inversion_eq_generated (hproduct : ReducedWordProduct C) (w : D.W) :
    C.inversionU w = C.generatedRoots {a | b.IsPos a ∧ ¬ b.IsPos (C.act w a)} := by
  obtain ⟨l, hl, rfl⟩ := C.coxeter.exists_isReduced w
  obtain ⟨hmem, hbij⟩ := hproduct l hl
  have he : C.inversionU (C.coxeter.wordProd l) =
      C.generatedRoots {a | a ∈ reversedSuffixRoots C l} := by
    apply le_antisymm
    · intro g hg
      obtain ⟨x, hx⟩ := hbij.surjective ⟨g, hg⟩
      have hvalue : rootFactorProduct C (reversedSuffixRoots C l) x = g :=
        congrArg Subtype.val hx
      rw [← hvalue]
      exact rootFactorProduct_mem_generated C _ x
    · apply iSup_le
      intro a
      apply iSup_le
      intro ha
      exact rootGroup_le_of_product_mem C _ _ hmem a ha
  rw [he]
  congr 1
  ext a
  exact (CarterReducedWordInversionDictionaryR15.reducedWordInversionDictionary C l hl).2.1 a

theorem U_eq_generated_positive {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) :
    D.U = C.generatedRoots {a | b.IsPos a} := by
  rw [← CarterGlobalLongestR15.inversion_longest_eq_U C hBN,
    inversion_eq_generated C hproduct]
  congr 1
  ext a
  exact and_iff_left_of_imp (CarterGlobalLongestR15.longest_reverses C a)

end Feit.CarterInversionGeneratedR15
