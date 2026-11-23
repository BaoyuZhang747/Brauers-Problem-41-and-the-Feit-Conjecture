import Feit.MarkedPointPartitionLabelsR6

/-! A finite permutation fixing every label at the unmarked source points
fixes the whole label function. Injectivity on the actual unmarked subtype
makes its restriction surjective, so no marked point can enter that subtype.
This is the finite-set step used after vanishing of unmarked Schur factors;
no nonzero coefficient or character premise is hidden in the construction. -/

noncomputable section
namespace Feit.MarkedPermutationRigidityR6

theorem labels_fixed_of_unmarked {X Y : Type*} [Finite X]
    (P : X → Y) (Λ : Y) (e : Equiv.Perm X)
    (hu : ∀x, P x≠Λ → P (e x)=P x) : ∀x, P (e x)=P x := by
  let U := {x : X // P x≠Λ}
  let g : U → U := fun x => ⟨e x.val,by rw [hu x.val x.property]; exact x.property⟩
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val hxy
  have hs : Function.Surjective g := Finite.surjective_of_injective hi
  intro x
  by_cases hx : P x=Λ
  · have he : P (e x)=Λ := by
      by_contra hh
      obtain ⟨y,hy⟩ := hs ⟨e x,hh⟩
      have heq : y.val=x := e.injective (congrArg Subtype.val hy)
      exact y.property (heq ▸ hx)
    exact he.trans hx.symm
  · exact hu x hx

theorem exists_unmarked_moved {X Y : Type*} [Finite X]
    (P : X → Y) (Λ : Y) (e : Equiv.Perm X) (h : P∘e≠P) :
    ∃x, P x≠Λ ∧ P (e x)≠P x := by
  classical
  by_contra hn
  push_neg at hn
  exact h (funext (labels_fixed_of_unmarked P Λ e hn))

end Feit.MarkedPermutationRigidityR6
