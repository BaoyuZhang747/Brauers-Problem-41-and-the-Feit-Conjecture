import Feit.CarterSplitRootCarrierR14
import Feit.RootBaseSpanSignsR15

/-! The local positive-root subgroup is normalized by the positive roots of
the smaller Levi. This follows from the original ordered commutators, with
conjugation extended from root groups to their actual generated subgroup. -/
noncomputable section
open scoped Classical commutatorElement
namespace Feit.CarterLocalRootNormalizationR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def localRootU (M J : Finset I) : Subgroup G :=
  C.generatedRoots {a | b.IsPos a ∧ a ∈ C.rootsIn J ∧ a ∉ C.rootsIn M}

theorem rootsIn_mono {M J : Finset I} (hMJ : M ⊆ J) :
    C.rootsIn M ⊆ C.rootsIn J := by
  intro a ha
  exact (show C.rootSpan M ≤ C.rootSpan J from Submodule.span_mono
    (Set.image_mono (show (M : Set I) ⊆ (J : Set I) from hMJ))) ha

theorem orderedRootProduct_mem (H : Subgroup G) (l : List I)
    (h : ∀ a ∈ l, C.rootGroup a ≤ H) {z : G}
    (hz : z ∈ orderedRootProduct C l) : z ∈ H := by
  obtain ⟨x, hx, rfl⟩ := hz
  apply H.list_prod_mem
  intro y hy
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
  exact h (l.get k) (List.get_mem l k) (hx k)

theorem positive_combination_mem_local (M J : Finset I)
    (hM : M ⊆ b.support) (hMJ : M ⊆ J) (a beta gamma : I)
    (ha : a ∈ C.rootsIn M)
    (hb : b.IsPos beta ∧ beta ∈ C.rootsIn J ∧ beta ∉ C.rootsIn M)
    (r s : ℕ) (hs : 0 < s)
    (he : P.root gamma = r • P.root a + s • P.root beta) :
    b.IsPos gamma ∧ gamma ∈ C.rootsIn J ∧ gamma ∉ C.rootsIn M := by
  have heq : P.root gamma = (r : ℚ) • P.root a + (s : ℚ) • P.root beta := by
    simpa only [Nat.cast_smul_eq_nsmul] using he
  have hsQ : 0 < (s : ℚ) := by exact_mod_cast hs
  have hrel : P.root gamma - (s : ℚ) • P.root beta ∈ C.rootSpan M := by
    rw [heq, add_sub_cancel_right]
    exact (C.rootSpan M).smul_mem (r : ℚ) ha
  refine ⟨(RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b M hM
    beta gamma (s : ℚ) hsQ hb.2.2 hrel).mpr hb.1, ?_, ?_⟩
  · change P.root gamma ∈ C.rootSpan J
    rw [heq]
    exact (C.rootSpan J).add_mem
      ((C.rootSpan J).smul_mem (r : ℚ) (rootsIn_mono C hMJ ha))
      ((C.rootSpan J).smul_mem (s : ℚ) hb.2.1)
  · intro hg
    have ht := (C.rootSpan M).sub_mem hg ((C.rootSpan M).smul_mem (r : ℚ) ha)
    have hsM : (s : ℚ) • P.root beta ∈ C.rootSpan M := by
      simpa only [heq, add_sub_cancel_left] using ht
    exact hb.2.2 ((C.rootSpan M).smul_mem_iff (ne_of_gt hsQ) |>.mp hsM)

theorem root_commutator_le (hcomm : OrderedCommutators C)
    (M J : Finset I) (hM : M ⊆ b.support) (hMJ : M ⊆ J)
    (a beta : I) (ha : b.IsPos a ∧ a ∈ C.rootsIn M)
    (hb : b.IsPos beta ∧ beta ∈ C.rootsIn J ∧ beta ∉ C.rootsIn M) :
    ⁅C.rootGroup a, C.rootGroup beta⁆ ≤ localRootU C M J := by
  obtain ⟨order, horder⟩ := hcomm
  letI := order
  have hne : a ≠ beta := fun he => hb.2.2 (he ▸ ha.2)
  obtain ⟨l, _, hl, hp⟩ := horder a beta ha.1 hb.1 hne
  intro z hz
  apply orderedRootProduct_mem C (localRootU C M J) l _ (hp z hz)
  intro gamma hg
  obtain ⟨_, _, r, s, _, hs, he⟩ := hl gamma hg
  have hc := positive_combination_mem_local C M J hM hMJ a beta gamma ha.2 hb r s hs he
  exact le_iSup_of_le gamma (le_iSup_of_le hc le_rfl)

theorem rootGroup_le_normalizer (hcomm : OrderedCommutators C)
    (M J : Finset I) (hM : M ⊆ b.support) (hMJ : M ⊆ J)
    (a : I) (ha : b.IsPos a ∧ a ∈ C.rootsIn M) :
    C.rootGroup a ≤ Subgroup.normalizer (localRootU C M J) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro x hx y hy
  have hmap : (localRootU C M J).map (MulAut.conj x).toMonoidHom ≤
      localRootU C M J := by
    change (⨆ beta ∈ {i | b.IsPos i ∧ i ∈ C.rootsIn J ∧ i ∉ C.rootsIn M},
      C.rootGroup beta).map (MulAut.conj x).toMonoidHom ≤ _
    simp only [Subgroup.map_iSup]
    refine iSup_le fun beta => iSup_le fun hb => ?_
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hz
    change MulAut.conj x v ∈ localRootU C M J
    rw [conj_eq_commutatorElement_mul]
    apply (localRootU C M J).mul_mem
    · exact root_commutator_le C hcomm M J hM hMJ a beta ha hb
        (Subgroup.commutator_mem_commutator hx hv)
    · have hle : C.rootGroup beta ≤ localRootU C M J :=
        le_iSup_of_le beta (le_iSup_of_le hb le_rfl)
      exact hle hv
  have h := hmap (Subgroup.mem_map.mpr ⟨y, hy, rfl⟩)
  change MulAut.conj x y ∈ localRootU C M J at h
  simpa only [MulAut.conj_apply] using h

theorem generated_le_normalizer (hcomm : OrderedCommutators C)
    (M J : Finset I) (hM : M ⊆ b.support) (hMJ : M ⊆ J) :
    C.generatedRoots {a | b.IsPos a ∧ a ∈ C.rootsIn M} ≤
      Subgroup.normalizer (localRootU C M J) := by
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact rootGroup_le_normalizer C hcomm M J hM hMJ a ha

end Feit.CarterLocalRootNormalizationR15
