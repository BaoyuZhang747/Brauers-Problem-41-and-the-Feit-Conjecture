import Feit.EvenDOriginalEigenWeightsR49

/-! Pull the original eigenlabel weights to the SAME diagonal torus
coordinates. Spectral support is explicit up to inverse pairs. The two
type-D root tests remain exact and a nonzero root is constructed, checking
the manuscript's proper root-subsystem calculation. Actual root-datum and
cocharacter/Levi realization and finite rational properness stay separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalRootSupportR49

theorem original_proper_zero_root_weights
    {K Y I : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    [Nontrivial I]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1)
    (coordinate : I → Y)
    (hsupport : ∀ y, ∃ i, coordinate i=y ∨ coordinate i=pi y) :
    ∃ w : I → ℤ,
      (∀ i j, w i-w j=0 ↔ eigenvalue (coordinate i)=eigenvalue (coordinate j)) ∧
      (∀ i j, w i+w j=0 ↔ eigenvalue (coordinate i)*eigenvalue (coordinate j)=1) ∧
      ∃ i j, i≠j ∧ (w i-w j≠0 ∨ w i+w j≠0) := by
  obtain ⟨v,hreverse,_hzero,hminus,hplus,y,hy⟩ :=
    EvenDOriginalEigenWeightsR49.original_eigenvalue_weights
      eigenvalue hinj pi hinverse hnontrivial
  let w : I → ℤ := fun i => v (coordinate i)
  refine ⟨w,(fun i j => hminus (coordinate i) (coordinate j)),
    (fun i j => hplus (coordinate i) (coordinate j)),?_⟩
  obtain ⟨i,hi⟩ := hsupport y
  have hwi : w i≠0 := by
    change v (coordinate i)≠0
    rcases hi with hi | hi
    · rw [hi]
      omega
    · rw [hi,hreverse]
      omega
  obtain ⟨j,hji⟩ := exists_ne i
  refine ⟨i,j,Ne.symm hji,?_⟩
  by_cases hm : w i-w j=0
  · exact Or.inr (by omega)
  · exact Or.inl hm

#check original_proper_zero_root_weights
end Feit.EvenDOriginalRootSupportR49
