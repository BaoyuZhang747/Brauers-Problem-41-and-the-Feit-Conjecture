import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite

/-! The literal proper-normalizer step in e8:real-odd. Nonidentity of the
original positive parameter and the trivial centre give strict bounds for
its actual centralizer. The precise dual order equality and the original
Lang ambient order equality transfer these bounds to the negative form.
Normality inside the SAME M then excludes M = S- by simplicity. No element
of C- corresponding to the positive parameter is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalNormalizerProperR50

theorem original_centralizer_card_bounds
    {S : Type*} [Group S] [Finite S]
    (s : S) (hs : s ≠ 1) (hcentre : Subgroup.center S = ⊥) :
    1 < Nat.card (Subgroup.centralizer ({s} : Set S)) ∧
    Nat.card (Subgroup.centralizer ({s} : Set S)) < Nat.card S := by
  let C := Subgroup.centralizer ({s} : Set S)
  have hsC : s ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hbot : C ≠ ⊥ := by
    intro h
    exact hs (by simpa only [h, Subgroup.mem_bot] using hsC)
  have htop : C ≠ ⊤ := by
    intro h
    have hz : s ∈ Subgroup.center S :=
      Subgroup.centralizer_eq_top_iff_subset.mp h (Set.mem_singleton s)
    exact hs (by simpa only [hcentre, Subgroup.mem_bot] using hz)
  refine ⟨C.one_lt_card_iff_ne_bot.mpr hbot, ?_⟩
  refine lt_iff_le_and_ne.mpr ⟨C.card_le_card_group, ?_⟩
  exact fun h => htop (C.card_eq_iff_eq_top.mp h)

theorem original_dual_centralizer_card_bounds
    {Splus Sminus : Type*} [Group Splus] [Finite Splus]
    [Group Sminus] [Finite Sminus]
    (s : Splus) (hs : s ≠ 1) (hcentre : Subgroup.center Splus = ⊥)
    (Cminus : Subgroup Sminus)
    (hdual : Nat.card Cminus = Nat.card (Subgroup.centralizer ({s} : Set Splus)))
    (hLang : Nat.card Sminus = Nat.card Splus) :
    1 < Nat.card Cminus ∧ Nat.card Cminus < Nat.card Sminus := by
  rw [hdual, hLang]
  exact original_centralizer_card_bounds s hs hcentre

theorem original_normalizer_proper
    {Splus Sminus : Type*} [Group Splus] [Finite Splus]
    [Group Sminus] [Finite Sminus] [IsSimpleGroup Sminus]
    (s : Splus) (hs : s ≠ 1) (hcentre : Subgroup.center Splus = ⊥)
    (Cminus M : Subgroup Sminus) (hCM : Cminus ≤ M)
    [(Cminus.subgroupOf M).Normal]
    (hdual : Nat.card Cminus = Nat.card (Subgroup.centralizer ({s} : Set Splus)))
    (hLang : Nat.card Sminus = Nat.card Splus) : M < ⊤ := by
  obtain ⟨hlower, hupper⟩ :=
    original_dual_centralizer_card_bounds s hs hcentre Cminus hdual hLang
  apply lt_top_iff_ne_top.mpr
  intro hM
  have hn : M ≤ Subgroup.normalizer (Cminus : Set Sminus) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hCM).mp inferInstance
  have hnTop : Subgroup.normalizer (Cminus : Set Sminus) = ⊤ :=
    top_le_iff.mp (hM ▸ hn)
  have hnC : Cminus.Normal := Subgroup.normalizer_eq_top_iff.mp hnTop
  rcases hnC.eq_bot_or_eq_top with hbot | htop
  · exact (Cminus.one_lt_card_iff_ne_bot.mp hlower) hbot
  · have heq : Nat.card Cminus = Nat.card Sminus := Cminus.card_eq_iff_eq_top.mpr htop
    exact (ne_of_lt hupper) heq

#check original_centralizer_card_bounds
#check original_dual_centralizer_card_bounds
#check original_normalizer_proper
end Feit.E8RealOddOriginalNormalizerProperR50
