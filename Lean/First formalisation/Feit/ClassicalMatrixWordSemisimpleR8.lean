import Feit.ClassicalBlockDLEquivarianceInterfaceR7
import Feit.WeightCentralizerFixedDeterminantR7

/-! Input-free semisimplicity of actual optional graph/coefficient/permutation
matrix words. Inverse preservation on a finite rational carrier follows from
injectivity, with no transformed-semisimplicity hypothesis. -/
noncomputable section
open scoped Classical
namespace Feit.ClassicalMatrixWordSemisimpleR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ProjectiveDiagonalCentralizerR6 WeightCentralizerFrobeniusPowerR6
open WeightCentralizerFixedDeterminantR7 PermutationDiagonalNormR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem ambient_diagonal (n : ℕ) (e : Equiv.Perm (Fin n)) (b : Bool)
    (f : L≃+*L) (u : Fin n→Lˣ) :
    ambient (Fin n) L e b f (diagonalUnit L (Fin n) u)=
      diagonalUnit L (Fin n) (tupleAction (Fin n) Lˣ e (scalarAction L b f) u) := by
  have h := congrArg Subtype.val
    (diagonal_action (Fin n) (fun _ => (0:ℤ)) L e (by simp) b f u)
  exact h

theorem word_semisimple (D : BlockDatum F L) (l : MatrixGL L D.n)
    (e : Equiv.Perm (Fin D.n)) (b : Bool) (f : L≃+*L)
    (s t : PGL L D.n)
    (hsquare : ∀g : MatrixGL L D.n,ProjGenLinGroup.mk g=s →
      t=ProjGenLinGroup.mk (matrixWord F L D l e b f g))
    (hs : semisimple F L D s) : semisimple F L D t := by
  obtain ⟨k,u,hk⟩ := hs
  refine ⟨l*ambient (Fin D.n) L e b f k,
    tupleAction (Fin D.n) Lˣ e (scalarAction L b f) u,?_⟩
  rw [hsquare _ hk.symm]
  apply congrArg ProjGenLinGroup.mk
  change l*ambient (Fin D.n) L e b f (k*diagonalUnit L (Fin D.n) u*k⁻¹)*l⁻¹=_
  rw [map_mul,map_mul,map_inv,ambient_diagonal]
  group

variable {X : Type*} [Finite X]

theorem inverse_preserves (a : Equiv.Perm X) (P : X→Prop)
    (hforward : ∀x,P x→P (a x)) : ∀x,P x→P (a.symm x) := by
  intro x hx
  let f : {y : X // P y}→{y : X // P y} := fun y => ⟨a y.val,hforward y.val y.property⟩
  have hf : Function.Injective f := by
    intro y z h
    exact Subtype.ext (a.injective (congrArg Subtype.val h))
  obtain ⟨y,hy⟩ := (Finite.surjective_of_injective hf) ⟨x,hx⟩
  have he : a y.val=x := congrArg Subtype.val hy
  have hval : y.val=a.symm x := by rw [←he,Equiv.symm_apply_apply]
  rw [←hval]
  exact y.property

end Feit.ClassicalMatrixWordSemisimpleR8
