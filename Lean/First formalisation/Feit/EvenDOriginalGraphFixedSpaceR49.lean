import Feit.EvenDOriginalGraphSignedR49

/-! The literal V_1 != 0 conclusion of original D1(iii), on the SAME
natural representation. The original signed/torus source constructs a
1-coordinate internally, then its actual hyperbolic basis vector is the
nonzero fixed vector. No 1-eigenvalue or fixed-vector outcome is an input.
Original source applicability remains explicit; whole even-D stays held. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.EvenDOriginalGraphFixedSpaceR49
open EvenDOriginalGraphSignedR49

theorem original_graph_class_has_nonzero_fixed_space
    {O D K I : Type*} [Group O] [Group D] [Field K] [CharP K 2]
    [Fintype I] [Nonempty I]
    (dickson : O →* D) (s j : O) (hj : dickson j≠1)
    (T : Subgroup O) (hsT : s∈T)
    (isMaxTorusC : Subgroup O → Prop) (hT : isMaxTorusC T)
    (hmax_image : ∀ c∈Subgroup.centralizer ({s} : Set O),
      isMaxTorusC (T.map (MulAut.conj c).toMonoidHom))
    (hconjugate_tori : ∀ A B : Subgroup O, isMaxTorusC A → isMaxTorusC B →
      ∃ y : (Subgroup.centralizer ({s} : Set O) ⊓ dickson.ker : Subgroup O),
        A.map (MulAut.conj (y : O)).toMonoidHom=B)
    (coordinate : O → I → Kˣ)
    (hnormalizer : ∀ n : O, T.map (MulAut.conj n).toMonoidHom=T →
      ∃ e : Equiv.Perm I, ∃ flip : I → Bool,
        (∀ t∈T, ∀ i, coordinate (n*t*n⁻¹) (e i)=
          if flip i then (coordinate t i)⁻¹ else coordinate t i) ∧
        ((∏ i, (if flip i then -1 else 1 : ℤ)) = -1 ↔ dickson n≠1))
    (hclass : ∃ g : dickson.ker, j*s*j⁻¹=(g : O)*s*(g : O)⁻¹)
    {V : Type*} [AddCommGroup V] [Module K V]
    (sAction : V →ₗ[K] V) (basisVector : I → V)
    (hbasis : ∀ i, basisVector i≠0)
    (hdiagonal : ∀ i, sAction (basisVector i)=(coordinate s i : K) • basisVector i) :
    ∃ v : V, v≠0 ∧ sAction v=v := by
  obtain ⟨i,hi⟩ := original_graph_class_has_one_from_torus
    dickson s j hj T hsT isMaxTorusC hT hmax_image hconjugate_tori
    coordinate hnormalizer hclass
  refine ⟨basisVector i,hbasis i,?_⟩
  rw [hdiagonal,hi,Units.val_one,one_smul]

#check original_graph_class_has_nonzero_fixed_space
end Feit.EvenDOriginalGraphFixedSpaceR49
