import Mathlib.Algebra.Group.Subgroup.Basic

/-! A homomorphism carried by the SAME two equivalences. Its separate
value theorem identifies it with the original ambient homomorphism on
every subgroup element; that identification is never an extra input. -/
noncomputable section
namespace Feit.EquivalenceInclusionValueR12

variable {X Y M N : Type*} [Group X] [Group Y] [Group M] [Group N]
  (A : Subgroup X) (B : Subgroup Y)

def inclusion (eM : M ≃* A) (eG : N ≃* B) (incl : M →* N) : A →* B :=
  eG.toMonoidHom.comp (incl.comp eM.symm.toMonoidHom)

theorem inclusion_value (eM : M ≃* A) (eG : N ≃* B) (incl : M →* N)
    (f : X →* Y) (h : ∀ g : M, f (eM g).val = (eG (incl g)).val) (q : A) :
    (inclusion A B eM eG incl q).val = f q.val := by
  have he := h (eM.symm q)
  rw [eM.apply_symm_apply] at he
  exact he.symm

end Feit.EquivalenceInclusionValueR12
