import Feit.CommonBoundedLinearPrimaryR6

/-! Genuine restriction of weighted HL indices to an injected alphabet.
Every omitted alphabet has weight greater than the total degree, so its
degree and actual Young diagram are necessarily zero. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetIndexRestrictionR6
open MultialphabetHallLittlewoodBasisR3 MultialphabetNormalizedBaseChangeR3
open PartitionShapeEquivalenceR3

variable {O B : Type*} [Fintype O] [Fintype B]
  (w : O → ℕ) (n N : ℕ)

theorem labels_injective : Function.Injective (labels w n N) := by
  rintro ⟨k,s⟩ ⟨k',s'⟩ he
  have hk : k = k' := by
    apply Subtype.ext
    funext o
    apply Fin.ext
    have hc := congrArg YoungDiagram.card (congrFun he o)
    simpa only [labels, diagram_card] using hc
  subst k'
  congr 1
  funext o
  apply (boundedEquiv n (k.val o).val).injective
  apply Subtype.ext
  apply Subtype.ext
  exact congrFun he o

theorem degree_zero_of_large_weight (i : Index w n N) (o : O) (ho : N < w o) :
    (i.1.val o).val = 0 := by
  have ht : w o * (i.1.val o).val ≤ ∑ a, w a * (i.1.val a).val :=
    Finset.single_le_sum (f := fun a => w a * (i.1.val a).val)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [i.1.property] at ht
  by_contra hz
  have hp : 0 < (i.1.val o).val := Nat.pos_of_ne_zero hz
  nlinarith

theorem labels_zero_of_large_weight (i : Index w n N) (o : O) (ho : N < w o) :
    labels w n N i o = ⊥ := by
  apply (MatrixPrimarySupportR3.diagram_card_eq_zero _).mp
  change (diagram (i.2 o)).card = 0
  rw [diagram_card, degree_zero_of_large_weight w n N i o ho]

variable (j : B → O) (hj : Function.Injective j)
  (hoff : ∀ o, o ∉ Set.range j → N < w o)

def restrictIndex (i : Index w n N) : Index (w ∘ j) n N :=
  ⟨⟨fun b => i.1.val (j b), by
    have he := Fintype.sum_of_injective j hj
      (fun b => w (j b) * (i.1.val (j b)).val)
      (fun o => w o * (i.1.val o).val) ?_ (fun _ => rfl)
    · exact he.trans i.1.property
    · intro o ho
      rw [degree_zero_of_large_weight w n N i o (hoff o ho), mul_zero]⟩,
    fun b => i.2 (j b)⟩

@[simp] theorem restrictIndex_labels (i : Index w n N) (b : B) :
    labels (w ∘ j) n N (restrictIndex w n N j hj hoff i) b = labels w n N i (j b) := rfl

theorem restrictIndex_injective : Function.Injective (restrictIndex w n N j hj hoff) := by
  intro i i' he
  apply labels_injective w n N
  funext o
  by_cases ho : o ∈ Set.range j
  · obtain ⟨b,rfl⟩ := ho
    exact congrArg (fun z => labels (w ∘ j) n N z b) he
  · rw [labels_zero_of_large_weight w n N i o (hoff o ho),
      labels_zero_of_large_weight w n N i' o (hoff o ho)]

theorem weightedStatistic_restrictIndex (i : Index w n N) :
    CharacteristicBasisNormalizationR3.weightedStatistic (w ∘ j)
      (labels (w ∘ j) n N (restrictIndex w n N j hj hoff i)) =
    CharacteristicBasisNormalizationR3.weightedStatistic w (labels w n N i) := by
  unfold CharacteristicBasisNormalizationR3.weightedStatistic
  apply Fintype.sum_of_injective j hj
  · intro o ho
    rw [labels_zero_of_large_weight w n N i o (hoff o ho)]
    unfold FiniteGreenAlphabetR3.partitionStatistic
    have hs : ∑ a : Fin ((⊥ : YoungDiagram).colLen 0), a.val * (⊥ : YoungDiagram).rowLen a.val = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact False.elim (YoungDiagram.notMem_bot (a.val, 0)
        (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
    rw [hs, mul_zero]
  · intro b
    rfl

end Feit.MultialphabetIndexRestrictionR6
