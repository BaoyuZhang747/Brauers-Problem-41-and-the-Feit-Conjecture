import Feit.WeightedScalarStabilizerR6
import Feit.ScalarGraphFixedCosetsR6

/-! The finite weighted-support branch of typea_assembly.tex 43--60.
The full scalar stabilizer and graph action are literal. The separate
geometric centralizer/quasi-isolation join is not asserted. -/

noncomputable section
open scoped Classical
namespace Feit.WeightedGraphSupportClassificationR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6

variable {L : Type*} [Field L]

theorem support_eq_double_coset (w : Lˣ → ℕ) (k : ℕ)
    (hH : stabilizer w = rootsOfUnity k L) (z lam mu : Lˣ)
    (hlam : lam ∈ support w) (hmu : mu ∈ support w)
    (hnot : mu ∉ OrdinaryUniformRootCosetR6.coset k lam)
    (hgraph : ∀ x ∈ support w, graphFixed (stabilizer w) z x) :
    support w = OrdinaryUniformRootCosetR6.coset (2*k) lam := by
  have hg : ∀ x ∈ support w, graphFixed (rootsOfUnity k L) z x := by
    simpa only [hH] using hgraph
  have hm := mem_double_coset k (hg lam hlam) (hg mu hmu)
  apply Set.Subset.antisymm
  · exact fun x hx => mem_double_coset k (hg lam hlam) (hg x hx)
  · rw [large_coset_eq_small_union k lam mu hm hnot]
    intro x hx
    rcases hx with hx | hx
    · exact coset_subset_support w hlam (by simpa only [hH] using hx)
    · exact coset_subset_support w hmu (by simpa only [hH] using hx)

theorem two_coset_weights_unequal (w : Lˣ → ℕ) (k : ℕ)
    (hH : stabilizer w = rootsOfUnity k L) (z lam mu : Lˣ)
    (hlam : lam ∈ support w) (hmu : mu ∈ support w)
    (hnot : mu ∉ OrdinaryUniformRootCosetR6.coset k lam)
    (hgraph : ∀ x ∈ support w, graphFixed (stabilizer w) z x) :
    w lam ≠ w mu := by
  intro heq
  have hs := support_eq_double_coset w k hH z lam mu hlam hmu hnot hgraph
  have hm : mu ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam := hs ▸ hmu
  have hu := large_coset_eq_small_union k lam mu hm hnot
  have hw : w = fun x =>
      if x ∈ ScalarCosetStabilizerR3.support (rootsOfUnity (2*k) L) lam then w lam else 0 := by
    funext x
    by_cases hx : x ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam
    · rw [if_pos hx]
      rw [hu] at hx
      rcases hx with hx | hx
      · exact weight_eq_of_same_coset w (by
          rw [hH]
          exact hx)
      · exact (weight_eq_of_same_coset w (lam := mu) (by
          rw [hH]
          exact hx)).trans heq.symm
    · rw [if_neg hx]
      by_contra hn
      exact hx (hs ▸ hn)
  have hlarge : stabilizer w = rootsOfUnity (2*k) L := by
    rw [hw]
    exact stabilizer_constant_coset _ lam (w lam) hlam
  apply hnot
  change lam⁻¹*mu ∈ rootsOfUnity k L
  rw [← hH, hlarge]
  exact hm

theorem graph_fixed_has_one_coset_char_two [CharP L 2] (k : ℕ)
    {z lam x : Lˣ}
    (hlam : graphFixed (rootsOfUnity k L) z lam)
    (hx : graphFixed (rootsOfUnity k L) z x) :
    x ∈ OrdinaryUniformRootCosetR6.coset k lam := by
  have h := mem_double_coset k hlam hx
  have hh : (lam⁻¹*x)^(2*k)=1 := (mem_rootsOfUnity _ _).mp h
  change lam⁻¹*x ∈ rootsOfUnity k L
  rw [mem_rootsOfUnity]
  rcases root_power_sign k hh with hp | hn
  · exact hp
  · have hm : (-1 : Lˣ)=1 := by
      apply Units.ext
      exact CharTwo.neg_eq 1
    exact hn.trans hm

end Feit.WeightedGraphSupportClassificationR6
