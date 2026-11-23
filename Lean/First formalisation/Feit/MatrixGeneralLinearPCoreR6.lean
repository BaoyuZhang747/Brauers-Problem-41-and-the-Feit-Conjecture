import Feit.GeneralLinearNormalPSubgroupR6
import Mathlib.FieldTheory.Finite.Basic

/-! Actual GL_d(F) has no nontrivial normal p-subgroup in defining
characteristic, including d=0. No group-classification input is used. -/

noncomputable section
namespace Feit.MatrixGeneralLinearPCoreR6

variable (K : Type*) [Field K] [Finite K]
  (I : Type*) [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p]

theorem natural_module_card_dvd [Nonempty I] : p ∣ Nat.card (I → K) := by
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨e,_,he⟩ := FiniteField.card K p
  have hpK : p ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card,he]
    exact dvd_pow_self p e.ne_zero
  rw [Nat.card_fun]
  exact hpK.trans (dvd_pow_self (Nat.card K) Nat.card_pos.ne')

theorem normal_p_subgroup_eq_bot (P : Subgroup (Matrix.GeneralLinearGroup I K))
    [P.Normal] (hP : IsPGroup p P) : P=⊥ := by
  by_cases hI : Nonempty I
  · letI : Nonempty I := hI
    let e : Matrix.GeneralLinearGroup I K ≃* LinearMap.GeneralLinearGroup K (I → K) :=
      Matrix.GeneralLinearGroup.toLin
    letI : (P.map e.toMonoidHom).Normal :=
      Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
    have hmap := GeneralLinearNormalPSubgroupR6.normal_p_subgroup_eq_bot K (I → K) p
      (P.map e.toMonoidHom) (hP.map e.toMonoidHom) (natural_module_card_dvd K I p)
    apply (Subgroup.eq_bot_iff_forall P).mpr
    intro a ha
    apply e.injective
    have h : e a ∈ P.map e.toMonoidHom := ⟨a,ha,rfl⟩
    rw [hmap] at h
    simpa using h
  · letI : IsEmpty I := not_nonempty_iff.mp hI
    apply (Subgroup.eq_bot_iff_forall P).mpr
    intro a _
    exact Subsingleton.elim a 1

end Feit.MatrixGeneralLinearPCoreR6
