import Feit.GeometricSourceProfileCycleIterationR8

/-! Every forward-fixed profile tuple comes from the original product of
finite cycle tori. The inverse uses the literal zero coordinate of each
original cycle; neither a new cycle enumeration nor an abstract torus
comparison is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceProfileTupleInverseR8
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7
open GeometricSourceProfileCycleIterationR8

variable {T : Type*} [CommGroup T] (φ : MulAut T) (m n : ℕ)
  [Finite (fixedTorus φ m)] (mu : Labels φ m ℂ n)

theorem tuple_iterate (u : Fin n → T)
    (hu : ∀ i, u (permutation φ m n mu i) = φ (u i)) (i : Fin n) (j : ℕ) :
    u ((permutation φ m n mu)^[j] i) = φ^[j] (u i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hu, ih, Function.iterate_succ_apply']

theorem primalTuple_injective : Function.Injective (primalTuple φ m n mu) := by
  intro x y h
  funext c
  apply Subtype.ext
  have hh := congrFun h (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
    ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)
  simpa only [primalTuple_index, Function.iterate_zero_apply] using hh

theorem exists_primalTuple (u : Fin n → T)
    (hu : ∀ i, u (permutation φ m n mu i) = φ (u i)) :
    ∃ x : Torus φ m n mu, primalTuple φ m n mu x = u := by
  let x : Torus φ m n mu := fun c => ⟨u (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
    ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩), by
      have hh := tuple_iterate φ m n mu u hu
        (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)
        (cycleDegree φ m n mu c)
      rw [permutation_period] at hh
      exact hh.symm⟩
  refine ⟨x, ?_⟩
  funext i
  obtain ⟨⟨c,j⟩, rfl⟩ := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).surjective i
  rw [primalTuple_index]
  change φ^[j.val] (u (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
    ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)) = _
  rw [← tuple_iterate φ m n mu u hu, permutation_from_zero]

end Feit.GeometricSourceProfileTupleInverseR8
