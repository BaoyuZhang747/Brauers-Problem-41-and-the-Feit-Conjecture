import Feit.ConductorWidthCodeRank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Generator rank of an elementary binary group -/

noncomputable section
namespace Feit.ConductorWidth.Code

local instance finiteBinary (W : Type*) [AddCommGroup W] [Module F₂ W]
    [FiniteDimensional F₂ W] : Finite W := Module.finite_of_finite F₂

theorem group_rank_eq_finrank (W : Type*) [AddCommGroup W] [Module F₂ W]
    [FiniteDimensional F₂ W] :
    Group.rank (Multiplicative W) = Module.finrank F₂ W := by
  classical
  letI : Finite W := Module.finite_of_finite F₂
  apply le_antisymm (group_rank_le_finrank W)
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec (Multiplicative W)
  let t : Finset W := s.image Multiplicative.toAdd
  let D : Submodule F₂ W := Submodule.span F₂ (t : Set W)
  have hsub : Subgroup.closure (s : Set (Multiplicative W)) ≤ D.toAddSubgroup.toSubgroup := by
    apply (Subgroup.closure_le (K := D.toAddSubgroup.toSubgroup)).mpr
    intro x hx
    change x.toAdd ∈ D
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hD : D = ⊤ := by
    apply top_unique
    intro w _
    exact hsub (by rw [hgen]; trivial : Multiplicative.ofAdd w ∈ Subgroup.closure (s : Set _))
  have hd := finrank_span_finset_le_card (R := F₂) t
  change Module.finrank F₂ D ≤ t.card at hd
  rw [hD, finrank_top] at hd
  exact hd.trans (Finset.card_image_le.trans_eq hs)

theorem elementary_rank_of_card (A : Type*) [CommGroup A] [Finite A]
    (hpow : ∀ a : A, a ^ 2 = 1) (n : ℕ) (hc : Nat.card A = 2 ^ n) :
    Group.rank A = n := by
  letI : Module (ZMod 2) (Additive A) := AddCommGroup.zmodModule fun a => by
    apply Additive.toMul.injective
    exact hpow a.toMul
  let e : Multiplicative (Additive A) ≃* A :=
    { toFun := fun x => x.toAdd.toMul
      invFun := fun x => Multiplicative.ofAdd (Additive.ofMul x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have heq : Module.finrank (ZMod 2) (Additive A) = n := by
    apply (pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1))
    change 2 ^ Module.finrank (ZMod 2) (Additive A) = 2 ^ n
    rw [← hc]
    symm
    calc
      Nat.card A = Nat.card (Additive A) := rfl
      _ = _ := by
        letI := Fintype.ofFinite (Additive A)
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [← Group.rank_congr e, group_rank_eq_finrank]
  exact heq

end Feit.ConductorWidth.Code
