import Feit.ScalarLabelPointExtensionR6
import Feit.WeightedStaircaseFamiliesR6

/-! The full weighted scalar stabilizer of the ACTUAL finite-torus labels.
Finite support, nonemptiness, root order and prime-to-characteristic order
are derived from the original label. No semisimple matrix classification
or geometric character identification is inferred. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ScalarLabelWeightedSupportR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 WeightedScalarStabilizerR6 WeightedStaircaseSupportR6
open ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

def weight (lam : ScalarLabels L phi d n) (x : Lˣ) : ℕ :=
  (pointLabel L phi d n lam x).card

theorem weight_frobenius (lam : ScalarLabels L phi d n) (x : Lˣ) :
    weight L phi d n lam (phi x)=weight L phi d n lam x := by
  unfold weight
  rw [pointLabel_frobenius]

theorem finite_support (lam : ScalarLabels L phi d n) :
    Set.Finite (support (weight L phi d n lam)) := by
  apply (pointLabel_finite_support L phi d n lam).subset
  intro x hx he
  apply hx
  change (pointLabel L phi d n lam x).card=0
  rw [he]
  rfl

theorem support_nonempty (lam : ScalarLabels L phi d n) (hn : 0<n) :
    (support (weight L phi d n lam)).Nonempty := by
  by_contra h
  have hz : ∀ x : fixedTorus phi d, weight L phi d n lam x.val=0 := by
    intro x
    by_contra hx
    exact h ⟨x.val,hx⟩
  have hs := pointLabel_sum L phi d n lam
  change (∑ x : fixedTorus phi d,weight L phi d n lam x.val)=n at hs
  simp only [hz,Finset.sum_const_zero] at hs
  omega

theorem stabilizer_finite (lam : ScalarLabels L phi d n) (hn : 0<n) :
    Finite (stabilizer (weight L phi d n lam)) := by
  letI : Finite (support (weight L phi d n lam)) := (finite_support L phi d n lam).to_subtype
  obtain ⟨x,hx⟩ := support_nonempty L phi d n lam hn
  exact finite_stabilizer _ hx

theorem stabilizer_roots (lam : ScalarLabels L phi d n) (hn : 0<n) :
    stabilizer (weight L phi d n lam)=
      rootsOfUnity (Nat.card (stabilizer (weight L phi d n lam))) L := by
  letI := stabilizer_finite L phi d n lam hn
  exact finite_subgroup_eq_roots _

theorem stabilizer_order_pos (lam : ScalarLabels L phi d n) (hn : 0<n) :
    0<Nat.card (stabilizer (weight L phi d n lam)) := by
  letI := stabilizer_finite L phi d n lam hn
  exact Nat.card_pos

theorem stabilizer_order_coprime (lam : ScalarLabels L phi d n) (hn : 0<n)
    (p : ℕ) [Fact p.Prime] [CharP L p] :
    (Nat.card (stabilizer (weight L phi d n lam))).Coprime p := by
  letI : Finite (support (weight L phi d n lam)) := (finite_support L phi d n lam).to_subtype
  obtain ⟨x,hx⟩ := support_nonempty L phi d n lam hn
  exact finite_stabilizer_card_coprime _ hx p

theorem staircase_point_labels (lam : ScalarLabels L phi d n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a) :
    ∀ x, ∃ a, pointLabel L phi d n lam x=staircase a := by
  have hzero : (⊥ : YoungDiagram)=staircase 0 := by
    apply YoungDiagram.ext
    simp [staircase]
  intro x
  by_cases hx : x ∈ fixedTorus phi d
  · rw [show x=(⟨x,hx⟩ : fixedTorus phi d).val from rfl,pointLabel_apply]
    unfold FinitePointPartitionLabelsR6.points FinitePointPartitionLabelsR6.extend
    split_ifs with h
    · exact hstairs _
    · exact ⟨0,hzero⟩
  · exact ⟨0,(pointLabel_outside L phi d n lam x hx).trans hzero⟩

end Feit.ScalarLabelWeightedSupportR6
