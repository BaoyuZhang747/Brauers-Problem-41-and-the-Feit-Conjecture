import Feit.FiniteScalarCosetWeightR6

/-! Recover the original total rank from literal one- and two-coset point
labels. Neither rank equality nor subgroup/coset cardinality is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ActualScalarCosetRanksR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 FiniteScalarCosetWeightR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem uniform_rank (lam : ScalarLabels L phi d n)
    (H : Subgroup Lˣ) [Finite H] (c : Lˣ) (A : YoungDiagram) (hA : A.card≠0)
    (hlabel : pointLabel L phi d n lam=fun x => if c⁻¹*x ∈ H then A else ⊥) :
    n=Nat.card H*A.card := by
  have hinc : ∀ x : Lˣ, c⁻¹*x ∈ H → x ∈ fixedTorus phi d := by
    intro x hx
    by_contra hn
    have he := pointLabel_outside L phi d n lam x hn
    simp only [hlabel,if_pos hx] at he
    exact hA (congrArg YoungDiagram.card he)
  have hs := pointLabel_sum L phi d n lam
  rw [hlabel] at hs
  have hc : (∑ x : fixedTorus phi d,
      (if c⁻¹*x.val ∈ H then A else ⊥).card)=
      ∑ x : fixedTorus phi d, if c⁻¹*x.val ∈ H then A.card else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  rw [hc,indicator_sum phi d H c hinc] at hs
  exact hs.symm

theorem two_coset_rank (lam : ScalarLabels L phi d n)
    (H : Subgroup Lˣ) [Finite H] (c e : Lˣ) (hne : c⁻¹*e ∉ H)
    (A B : YoungDiagram) (hA : A.card≠0) (hB : B.card≠0)
    (hlabel : pointLabel L phi d n lam=fun x =>
      if c⁻¹*x ∈ H then A else if e⁻¹*x ∈ H then B else ⊥) :
    n=Nat.card H*(A.card+B.card) := by
  have hic : ∀ x : Lˣ, c⁻¹*x ∈ H → x ∈ fixedTorus phi d := by
    intro x hx
    by_contra hn
    have he := pointLabel_outside L phi d n lam x hn
    simp only [hlabel,if_pos hx] at he
    exact hA (congrArg YoungDiagram.card he)
  have hie : ∀ x : Lˣ, e⁻¹*x ∈ H → x ∈ fixedTorus phi d := by
    intro x hx
    by_contra hn
    have hc : c⁻¹*x ∉ H := fun hc => cosets_disjoint H c e hne x hc hx
    have he := pointLabel_outside L phi d n lam x hn
    simp only [hlabel,if_neg hc,if_pos hx] at he
    exact hB (congrArg YoungDiagram.card he)
  have hw : ∀ x : Lˣ, (pointLabel L phi d n lam x).card=
      (if c⁻¹*x ∈ H then A.card else 0)+(if e⁻¹*x ∈ H then B.card else 0) := by
    intro x
    rw [hlabel]
    by_cases hc : c⁻¹*x ∈ H
    · have he := cosets_disjoint H c e hne x hc
      simp only [if_pos hc,if_neg he,add_zero]
    · by_cases he : e⁻¹*x ∈ H <;> simp [hc,he]
  have hs := pointLabel_sum L phi d n lam
  simp only [hw,Finset.sum_add_distrib] at hs
  rw [indicator_sum phi d H c hic,indicator_sum phi d H e hie] at hs
  rw [Nat.mul_add]
  exact hs.symm

end Feit.ActualScalarCosetRanksR6
