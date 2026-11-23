import Feit.B2SimpleGeneratorSwapR30
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleModule.Basic

/-! The actual rational column-label permutation determines the action on
the full central block idempotents. This identity can be transported by
scalar extension without treating a complex simple action as rational simple. -/
noncomputable section
namespace Feit.B2CentralBlockSwapR30
open B2RationalSplitModelInputR30 B2SimpleGeneratorSwapR30
open MatrixProductSimpleActionR27
open scoped Matrix

variable {Q : ℚ} (h : Input Q)

def columnAction (i : Label) : Hecke Q →ₐ[ℚ] Module.End ℚ (Column i) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp
    ((Pi.evalAlgHom ℚ (fun l : Label => Matrix (Index l) (Index l) ℚ) i).comp
      (split h).toAlgHom)

theorem columnAction_apply (i : Label) (x : Hecke Q) (v : Column i) :
    columnAction h i x v = split h x i *ᵥ v := rfl

theorem column_nontrivial (i : Label) : Nontrivial (Column i) := by
  cases i <;> dsimp [Column, Index, size] <;> infer_instance

theorem columnAction_surjective (i : Label) : Function.Surjective (columnAction h i) := by
  intro f
  refine ⟨(split h).symm (Pi.single i (LinearMap.toMatrixAlgEquiv' f)), ?_⟩
  change Matrix.toLinAlgEquiv'
    (split h ((split h).symm (Pi.single i (LinearMap.toMatrixAlgEquiv' f))) i) = f
  rw [(split h).apply_symm_apply]
  simp only [Pi.single_eq_same, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']

theorem column_simple (i : Label) : IsSimpleAction (columnAction h i) := by
  letI := column_nontrivial i
  intro P hP
  by_cases hzero : P = ⊥
  · exact Or.inl hzero
  · right
    apply top_unique
    intro w _
    obtain ⟨v, hv, hv0⟩ := P.ne_bot_iff.mp hzero
    obtain ⟨f, hf⟩ := IsSimpleModule.toSpanSingleton_surjective
      (Module.End ℚ (Column i)) hv0 w
    change f v = w at hf
    obtain ⟨a, ha⟩ := columnAction_surjective h i f
    have hh := hP a v hv
    rw [ha] at hh
    exact hf ▸ hh

theorem column_has_label (i : Label) :
    letI := column_nontrivial i
    HasLabel h (columnAction h i) i := by
  letI := column_nontrivial i
  exact ⟨LinearEquiv.refl ℚ _, fun _ _ => rfl⟩

def centralBlock (k : Label) : Hecke Q := (split h).symm (Pi.single k 1)

theorem centralBlock_mulVec (k i : Label) (v : Column i) :
    split h (centralBlock h k) i *ᵥ v = if i = k then v else 0 := by
  by_cases hik : i = k
  · subst i
    simp [centralBlock]
  · simp [centralBlock, hik, Ne.symm hik]

theorem twisted_centralBlock_mulVec (hQ : Q ≠ -1)
    (θ : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (h0 : θ (gen Q 0) = gen Q 1) (h1 : θ (gen Q 1) = gen Q 0)
    (k i : Label) (w : Column i) :
    split h (θ (centralBlock h k)) i *ᵥ w =
      if swapLabel i = k then w else 0 := by
  letI := column_nontrivial i
  obtain ⟨F, hF⟩ := twisted_label_exists h hQ θ h0 h1
    (columnAction h i) (column_simple h i) i (column_has_label h i)
  have hh := hF (centralBlock h k) (F.symm w)
  change F (split h (centralBlock h k) (swapLabel i) *ᵥ F.symm w) =
    split h (θ (centralBlock h k)) i *ᵥ F (F.symm w) at hh
  rw [F.apply_symm_apply, centralBlock_mulVec] at hh
  by_cases hik : swapLabel i = k
  · rw [if_pos hik, F.apply_symm_apply] at hh
    simpa only [if_pos hik] using hh.symm
  · rw [if_neg hik, map_zero] at hh
    simpa only [if_neg hik] using hh.symm

theorem centralBlock_swap (hQ : Q ≠ -1)
    (θ : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (h0 : θ (gen Q 0) = gen Q 1) (h1 : θ (gen Q 1) = gen Q 0)
    (k : Label) : θ (centralBlock h k) = centralBlock h (swapLabel k) := by
  apply (split h).injective
  funext i
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [twisted_centralBlock_mulVec h hQ θ h0 h1, centralBlock_mulVec]
  by_cases hik : swapLabel i = k
  · have his : i = swapLabel k := by
      simpa only [swapLabel_square] using congrArg swapLabel hik
    rw [if_pos hik, if_pos his]
  · have his : i ≠ swapLabel k := by
      intro he
      apply hik
      rw [he, swapLabel_square]
    rw [if_neg hik, if_neg his]

end Feit.B2CentralBlockSwapR30
