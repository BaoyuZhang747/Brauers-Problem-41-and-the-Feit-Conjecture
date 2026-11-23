import Feit.EvenDOriginalGraphStableLeviR49

/-! Original graph branch, even_d_levi lines199--209. The SAME signed
torus type preserves the distinguished rational plane, hence its lattice
action commutes with the first-coordinate graph sign change. The inverse
action used on the dual lattice commutes as well. This is only the original
finite-coordinate deduction: construction of the rational plane/tori,
their original Frobenius type and the dual root-datum realization remain
precise source applications. No graph-stable torus or parabolic conclusion
is imported as a premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGraphSignedTypeR50
open EvenDOriginalGraphCocharacterR49

theorem original_signed_type_commutes_graph
    {I : Type*} [DecidableEq I]
    (i0 : I) (e : Equiv.Perm I) (flip : I → Bool)
    (he : e i0=i0) (W : Equiv.Perm (I → ℤ))
    (hW : ∀ x i, W x i=if flip i then -x (e i) else x (e i)) :
    ∀ x, W (signChange i0 x)=signChange i0 (W x) := by
  intro x
  funext i
  have hi : e i=i0 ↔ i=i0 := by
    constructor
    · intro h
      exact e.injective (h.trans he.symm)
    · rintro rfl
      exact he
  rw [hW]
  by_cases h : i=i0
  · subst i
    cases hf : flip i0 <;>
      simp only [signChange,he,hf,if_true,Bool.false_eq_true,if_false,
        hW,neg_neg]
  · have hne : e i≠i0 := fun h' => h (hi.mp h')
    cases hf : flip i <;>
      simp only [signChange,h,hne,hf,if_neg,if_false,if_true,
        Bool.false_eq_true,hW]

/-- Contravariant duality uses the SAME inverse signed action. -/
theorem original_dual_signed_type_commutes_graph
    {I : Type*} [DecidableEq I]
    (i0 : I) (e : Equiv.Perm I) (flip : I → Bool)
    (he : e i0=i0) (W : Equiv.Perm (I → ℤ))
    (hW : ∀ x i, W x i=if flip i then -x (e i) else x (e i)) :
    ∀ x, W.symm (signChange i0 x)=signChange i0 (W.symm x) := by
  intro x
  apply W.injective
  calc
    W (W.symm (signChange i0 x))=signChange i0 x := W.apply_symm_apply _
    _=signChange i0 (W (W.symm x)) := by rw [W.apply_symm_apply]
    _=W (signChange i0 (W.symm x)) :=
      (original_signed_type_commutes_graph i0 e flip he W hW _).symm

#check original_signed_type_commutes_graph
#check original_dual_signed_type_commutes_graph
end Feit.EvenDOriginalGraphSignedTypeR50
