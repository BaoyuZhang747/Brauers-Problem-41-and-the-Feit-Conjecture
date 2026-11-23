import Feit.TypeAProjectiveInnerChartsR8

/-! Derive normalizer membership of the LITERAL wrap holonomy from
stability of the ACTUAL chart subgroup under the actual return word.
The stability hypothesis is retained; no trivial holonomy or inverse
Frobenius scheme map is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveHolonomyNormalizerR9

section General
variable {G T : Type*} [Group G] [Group T]

/-- A chart square and exact subgroup stability force the literal inner
holonomy to normalize the original chart model. -/
theorem normalizes_of_chart (E : T→*G) (C F : MulAut G) (R : MulAut T) (W : G)
    (hcomm : ∀t,F (C (E t))=C (MulAut.conj W (E (R t))))
    (hstable : ((C.toMonoidHom.comp E).range).map F.toMonoidHom=
      (C.toMonoidHom.comp E).range) :
    W∈Subgroup.normalizer (E.range:Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply le_antisymm
  · rintro z ⟨a,⟨t,rfl⟩,rfl⟩
    have hc : C (MulAut.conj W (E t))∈(C.toMonoidHom.comp E).range := by
      rw [←hstable]
      refine ⟨C (E (R.symm t)),⟨R.symm t,rfl⟩,?_⟩
      change F (C (E (R.symm t)))=C (MulAut.conj W (E t))
      rw [hcomm,MulEquiv.apply_symm_apply]
    obtain ⟨u,hu⟩ := hc
    exact ⟨u,C.injective hu⟩
  · rintro z ⟨t,rfl⟩
    have hc : C (E t)∈(C.toMonoidHom.comp E).range := ⟨t,rfl⟩
    rw [←hstable] at hc
    obtain ⟨a,⟨u,rfl⟩,hu⟩ := hc
    refine ⟨E (R u),⟨R u,rfl⟩,?_⟩
    apply C.injective
    exact (hcomm u).symm.trans hu

end General
open Matrix TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8
open TypeAProjectiveInnerChartsR8 TypeADiagonalTorusRepresentationR8
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem literal_holonomy_normalizes (e : ℕ→Equiv.Perm I) (b : ℕ→Bool)
    (f : ℕ→L≃+*L) (Y : ℕ→GeneralLinearGroup I L) (C : GeneralLinearGroup I L)
    (v : Equiv.Perm I) (c : Bool) (g : L≃+*L) (Z : GeneralLinearGroup I L) (r : ℕ)
    (hstable : (chart I L C).range.map
      (returnAction I L (steps I L e b f Y) (step I L v c g Z) r).toMonoidHom=
        (chart I L C).range) :
    ProjGenLinGroup.mk (holonomy I L v c g Z C (conjugators I L e b f Y C r))∈
      Subgroup.normalizer (diagonalSubgroup I L:Set (ProjGenLinGroup I L)) := by
  exact normalizes_of_chart (embedding I L) (MulAut.conj (ProjGenLinGroup.mk C))
    (returnAction I L (steps I L e b f Y) (step I L v c g Z) r)
    ((diagonalPrefix I L e b f r).trans
      (quotientAction I L v (ScalarLabelOptionalFieldR7.unitAction L c g)))
    (ProjGenLinGroup.mk (holonomy I L v c g Z C (conjugators I L e b f Y C r)))
    (return_chart I L e b f Y C v c g Z r) hstable

end Feit.TypeAProjectiveHolonomyNormalizerR9
