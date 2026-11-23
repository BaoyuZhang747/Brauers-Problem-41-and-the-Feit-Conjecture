import Feit.E7D4OriginalAdjointParentsR45
import Feit.E7OrderFourOriginalLabelsR46

/-! The twenty actual adjoint-parent restriction characters, chosen once
per moved component orbit. Distinctness follows from the retained
index-two Clifford theorem and the literal component action. The raw
quotient-twist identity is supplied by OriginalAdjointParents; no character
count, restriction irreducibility or representative bijection is assumed.
Inflation along the original cover preserves the twenty characters. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderFourOriginalSingleRestrictionsR46
open E7OrderFourOriginalLabelsR46

private theorem single_index (i : SingleIndex) :
    packetIndex (singleLabel i) = Sum.inr i :=
  packetIndex_representative (Sum.inr i)

theorem single_label_injective : Function.Injective singleLabel := by
  intro i j he
  have hh := congrArg packetIndex he
  rw [single_index,single_index] at hh
  exact Sum.inr.inj hh

theorem single_opposite_disjoint : Disjoint (Set.range singleLabel)
    (Set.range (fun i : SingleIndex => component (singleLabel i))) := by
  apply Set.disjoint_left.mpr
  rintro label ⟨i,rfl⟩ ⟨j,he⟩
  have hh := congrArg packetIndex he
  rw [packetIndex_component,single_index,single_index] at hh
  have hij : j=i := Sum.inr.inj hh
  subst j
  exact single_moved i he

variable {D : Type} [Group D] [Finite D] (S : Subgroup D) [S.Normal]
  (epsilon : D ⧸ S →* ℂˣ) (hindex : Nat.card (D ⧸ S) = 2) (hne : epsilon ≠ 1)
  (J : SplitLabel → Irr D) (hJ : Function.Injective J)
  (htwist : ∀ i, (J i).twist (epsilon.comp (QuotientGroup.mk' S)) = J (component i))

def selectedParents : Set (Irr D) := Set.range (fun i : SingleIndex => J (singleLabel i))
def oppositeParents : Set (Irr D) := Set.range (fun i : SingleIndex => J (component (singleLabel i)))

include hJ in
theorem original_parent_disjoint : Disjoint (selectedParents J) (oppositeParents J) := by
  apply Set.disjoint_left.mpr
  rintro chi ⟨i,rfl⟩ ⟨j,he⟩
  exact Set.disjoint_left.mp single_opposite_disjoint ⟨i,rfl⟩ ⟨j,hJ he⟩

include htwist in
theorem original_parent_twist (chi : Irr D) (hchi : chi ∈ selectedParents J) :
    chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ oppositeParents J := by
  obtain ⟨i,rfl⟩ := hchi
  exact ⟨i,(htwist (singleLabel i)).symm⟩

include hindex hne hJ htwist in
/-- Actual distinct restrictions of the twenty chosen original parents. -/
theorem original_restrictions20 :
    ∃ rho : SingleIndex → OrdinaryIrreducibleCharacter S,
      (∀ i, (rho i).character = (J (singleLabel i) : D → ℂ) ∘ S.subtype) ∧
      Function.Injective (fun i => Irr.ofOrdinary (rho i)) ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (rho i))) = 20 := by
  classical
  have hex (i : SingleIndex) : ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = (J (singleLabel i) : D → ℂ) ∘ S.subtype :=
    E7OddConnectedInvolutionSeriesR39.actual_restriction S (selectedParents J)
      (oppositeParents J) epsilon hindex hne (original_parent_disjoint J hJ)
      (original_parent_twist S epsilon J htwist) ⟨i,rfl⟩
  choose rho hrho using hex
  have hinj : Function.Injective (fun i => Irr.ofOrdinary (rho i)) := by
    intro i j he
    have hc : (J (singleLabel i) : D → ℂ) ∘ S.subtype =
        (J (singleLabel j) : D → ℂ) ∘ S.subtype := by
      rw [← hrho i,← hrho j]
      funext s
      exact congrArg (fun chi : Irr S => chi s) he
    have hj := E7OddConnectedInvolutionSeriesR39.restriction_injective S
      (selectedParents J) (oppositeParents J) epsilon hindex hne
      (original_parent_disjoint J hJ) (original_parent_twist S epsilon J htwist)
      (show J (singleLabel i) ∈ selectedParents J from ⟨i,rfl⟩)
      (show J (singleLabel j) ∈ selectedParents J from ⟨j,rfl⟩) hc
    exact single_label_injective (hJ hj)
  let E : SingleIndex ≃ Set.range (fun i => Irr.ofOrdinary (rho i)) :=
    Equiv.ofBijective (fun i => ⟨Irr.ofOrdinary (rho i),i,rfl⟩) ⟨by
      intro i j h
      exact hinj (congrArg Subtype.val h),by
      rintro ⟨chi,i,rfl⟩
      exact ⟨i,rfl⟩⟩
  exact ⟨rho,hrho,hinj,(Nat.card_congr E).symm.trans (by simpa only [Nat.card_eq_fintype_card] using single_index_card)⟩

include hindex hne hJ htwist in
/-- The same original cover has twenty distinct inflated restrictions. -/
theorem original_inflated20 {N : Type} [Group N] (pi : N →* S)
    (hpi : Function.Surjective pi) :
    ∃ theta : SingleIndex → OrdinaryIrreducibleCharacter N,
      (∀ i n, (theta i).character n = J (singleLabel i) (pi n)) ∧
      Function.Injective (fun i => Irr.ofOrdinary (theta i)) ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta i))) = 20 := by
  classical
  obtain ⟨rho,hrho,hinj,_⟩ := original_restrictions20 S epsilon hindex hne J hJ htwist
  let theta (i : SingleIndex) := (rho i).pullback pi hpi
  have htheta (i : SingleIndex) (n : N) : (theta i).character n = J (singleLabel i) (pi n) :=
    congrFun (hrho i) (pi n)
  have hi : Function.Injective (fun i => Irr.ofOrdinary (theta i)) := by
    intro i j he
    apply hinj
    apply Irr.ext
    intro s
    obtain ⟨n,rfl⟩ := hpi s
    exact congrArg (fun chi : Irr N => chi n) he
  let E : SingleIndex ≃ Set.range (fun i => Irr.ofOrdinary (theta i)) :=
    Equiv.ofBijective (fun i => ⟨Irr.ofOrdinary (theta i),i,rfl⟩) ⟨by
      intro i j h
      exact hi (congrArg Subtype.val h),by
      rintro ⟨chi,i,rfl⟩
      exact ⟨i,rfl⟩⟩
  exact ⟨theta,htheta,hi,(Nat.card_congr E).symm.trans (by simpa only [Nat.card_eq_fintype_card] using single_index_card)⟩

end Feit.E7OrderFourOriginalSingleRestrictionsR46
