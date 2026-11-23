import Feit.CarterSplitFieldCardinalityR20
import Feit.CarterTorusPCoreR15

/-! The original nonempty Levi cannot be conjugate to the principal torus.
Its SAME pinned root group is a nontrivial p-group. The retained p-prime
torus theorem excludes its conjugate from the torus. This supplies the
different-Levi condition for GM3.1.17, without asserting HC disjointness. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalLeviNonconjugacyR57
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN pin in
/-- Literal conjugacy of the SAME Levi subgroups, not a supplied support flag. -/
theorem original_nonempty_levi_not_torus_conjugate
    (J : Finset I) (hJ : J.Nonempty) (g : G) :
    C.conjugate g (C.levi J) ≠ C.levi ∅ := by
  intro heq
  rw [CarterTorusPCoreR15.levi_empty C] at heq
  obtain ⟨a, ha⟩ := hJ
  have haR : a ∈ C.rootsIn J := by
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  have hRL : C.rootGroup a ≤ C.levi J :=
    (le_iSup_of_le a (le_iSup (fun _ : a ∈ C.rootsIn J => C.rootGroup a) haR)).trans le_sup_right
  have hT : (C.rootGroup a).map (MulAut.conj g).toMonoidHom ≤ D.T := by
    rw [← heq]
    exact Subgroup.map_mono hRL
  have hbot := CarterTorusPCoreR15.p_subgroup_le_torus_eq_bot C hBN
    ((C.rootGroup a).map (MulAut.conj g).toMonoidHom)
    ((CarterSplitFieldCardinalityR20.rootGroup_isPGroup C hBN a).map
      (MulAut.conj g).toMonoidHom) hT
  have hrootbot : C.rootGroup a = ⊥ :=
    ((C.rootGroup a).map_eq_bot_iff_of_injective (MulAut.conj g).injective).mp hbot
  have hcard : Fintype.card k = 1 := by
    rw [← pin.rootGroup_card a, hrootbot]
    simp
  have hlarge : 1 < Fintype.card k := Fintype.one_lt_card
  rw [hcard] at hlarge
  exact (lt_irrefl 1) hlarge

end Feit.E7A1D6OriginalLeviNonconjugacyR57
