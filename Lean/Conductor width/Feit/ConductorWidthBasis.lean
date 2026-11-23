import Feit.ConductorWidthKernel
import Feit.ConductorWidthSign
import Feit.ConductorWidthSpace
import Feit.ConductorWidthPerturb

/-! The actual common-kernel character tuple and local-order-two step. -/

noncomputable section
namespace Feit.ConductorWidth
open scoped Classical

variable {A : Type*} [CommGroup A] [Finite A]

theorem exists_characters_kernel_pair (U : Submodule (ZMod 2) (TwoTorsionSpace A))
    (z : U) (hz : z ≠ 0) :
    ∃ η : Fin (Module.finrank (ZMod 2) U - 1) → A →* ℂˣ,
      ∀ v : U, (∀ i, η i (v.val.toMul : A) = 1) ↔ v = 0 ∨ v = z := by
  obtain ⟨f, hf⟩ := exists_forms_kernel_pair z hz
  choose η hη using fun i => exists_complex_character_of_binary_form U (f i)
  refine ⟨η, ?_⟩
  intro v
  simp_rw [hη, binarySign_eq_one_iff]
  exact hf v

/-- Once distinct nonzero local involutions lie in U, the actual quotient
basis and character perturbation exclude cyclic local groups of larger order.
The no-cover premise is supplied by the original-character width equality. -/
theorem local_card_le_two_of_no_cover {T : Type*}
    (s : Finset T) (J : T → Subgroup A)
    (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (u : T → U)
    (hzero : ∀ t ∈ s, u t ≠ 0) (hinj : Set.InjOn u (s : Set T))
    (hmem : ∀ t ∈ s, ((u t).val.toMul : A) ∈ J t)
    (hcyclic : ∀ t ∈ s, IsCyclic (J t))
    (hdim : 2 ≤ Module.finrank (ZMod 2) U)
    (hno : ¬ ∃ η : Fin (Module.finrank (ZMod 2) U - 1) → A →* ℂˣ,
      ∀ t ∈ s, ∃ i, η i ∉ annihilator (J t)) :
    ∀ t ∈ s, Nat.card (J t) ≤ 2 := by
  classical
  intro t₀ ht₀
  by_contra hcard
  letI : IsCyclic (J t₀) := hcyclic t₀ ht₀
  obtain ⟨η, hη⟩ := exists_characters_kernel_pair U (u t₀) (hzero t₀ ht₀)
  obtain ⟨η', hpreserve, hdetect⟩ := exists_preserving_tuple_detects_cyclic
    (spaceSubgroup U) (J t₀) (spaceSubgroup_pow_two U) (Nat.lt_of_not_ge hcard)
    (show 0 < Module.finrank (ZMod 2) U - 1 by omega) η
  apply hno
  refine ⟨η', ?_⟩
  intro t ht
  by_cases heq : t = t₀
  · subst t
    exact hdetect
  have hn : ¬ ∀ i, η i ((u t).val.toMul : A) = 1 := by
    intro hall
    rcases (hη (u t)).mp hall with h | h
    · exact hzero t ht h
    · exact heq (hinj ht ht₀ h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hin : ((u t).val.toMul : A) ∈ spaceSubgroup U :=
    (mem_spaceSubgroup_iff U _).mpr ⟨u t, rfl⟩
  refine ⟨i, ?_⟩
  intro hbad
  apply hi
  rw [← hpreserve i _ hin]
  exact hbad _ (hmem t ht)

theorem local_card_eq_two_of_no_cover {T : Type*}
    (s : Finset T) (J : T → Subgroup A)
    (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (u : T → U)
    (hzero : ∀ t ∈ s, u t ≠ 0) (hinj : Set.InjOn u (s : Set T))
    (hmem : ∀ t ∈ s, ((u t).val.toMul : A) ∈ J t)
    (hcyclic : ∀ t ∈ s, IsCyclic (J t)) (hne : ∀ t ∈ s, J t ≠ ⊥)
    (hdim : 2 ≤ Module.finrank (ZMod 2) U)
    (hno : ¬ ∃ η : Fin (Module.finrank (ZMod 2) U - 1) → A →* ℂˣ,
      ∀ t ∈ s, ∃ i, η i ∉ annihilator (J t)) :
    ∀ t ∈ s, Nat.card (J t) = 2 := by
  intro t ht
  have hu := local_card_le_two_of_no_cover s J U u hzero hinj hmem hcyclic hdim hno t ht
  letI : Nontrivial (J t) := (Subgroup.nontrivial_iff_ne_bot (J t)).mpr (hne t ht)
  have hl := Finite.one_lt_card (α := J t)
  omega

end Feit.ConductorWidth
