import Feit.ActualScalarStaircaseDichotomyR6
import Feit.ScalarLabelProjectiveCentralizerR6

/-! The literal rank-three staircase alternatives on the full scalar group.
The total size comes from the original bounded scalar label. No support shape
is supplied. Source: typea_assembly.tex 65--85. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ActualScalarRankThreeLabelsR6
open StaircaseYoungDiagramsR2 StaircaseDimensionR3 StaircaseInductionRestrictionR3
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6

private theorem finite_profiles {X : Type*} [Fintype X] (P : X → YoungDiagram)
    (hstairs : ∀x,∃a,P x=staircase a) (hsum : ∑x,(P x).card=3) :
    (∃c,∀x,P x=if x=c then staircase 2 else ⊥) ∨
    (∃a b c,a≠b ∧ a≠c ∧ b≠c ∧ ∀x,P x=if x=a ∨ x=b ∨ x=c then staircase 1 else ⊥) := by
  have hsmall (x : X) : P x=⊥ ∨ P x=staircase 1 ∨ P x=staircase 2 := by
    have hle : (P x).card≤3 := by
      simpa only [hsum] using Finset.single_le_sum (f:=fun y:X => (P y).card)
        (fun y _ => Nat.zero_le _) (Finset.mem_univ x)
    obtain ⟨a,ha⟩ := hstairs x
    have hd : dimension a≤3 := by simpa only [ha,staircase_card] using hle
    have ht := twice_dimension a
    have ha2 : a≤2 := by nlinarith
    interval_cases a
    · left
      rw [ha]
      apply YoungDiagram.ext
      simp [staircase]
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  by_cases htwo : ∃c,P c=staircase 2
  · obtain ⟨c,hc⟩ := htwo
    refine Or.inl ⟨c,fun x => ?_⟩
    by_cases hxc : x=c
    · simpa [hxc] using hc
    · rw [if_neg hxc]
      have he := Finset.sum_erase_add (s:=Finset.univ) (fun y:X => (P y).card) (Finset.mem_univ c)
      have hc3 : (P c).card=3 := by rw [hc,staircase_card_eq]
      have hz : ∑y∈Finset.univ.erase c,(P y).card=0 := by omega
      have hx := Finset.single_le_sum (f:=fun y:X => (P y).card)
        (fun y _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hxc,Finset.mem_univ x⟩)
      have hx0 : (P x).card=0 := by omega
      exact (MatrixPrimarySupportR3.diagram_card_eq_zero _).mp hx0
  · have h01 (x : X) : P x=⊥ ∨ P x=staircase 1 :=
      (hsmall x).elim Or.inl (fun h => h.elim Or.inr (fun h => False.elim (htwo ⟨x,h⟩)))
    let S := Finset.univ.filter (fun x => P x≠⊥)
    have hcard : S.card=3 := by
      have he : (∑x,(P x).card)=∑x∈S,1 := by
        rw [show (∑x∈S,1)=∑x,if P x≠⊥ then 1 else 0 from
          Finset.sum_filter (fun x => P x≠⊥) (fun _ => 1)]
        apply Finset.sum_congr rfl
        intro x _
        rcases h01 x with hx | hx
        · simp [hx]
        · have hn : staircase 1≠⊥ := by
            intro h; have := congrArg YoungDiagram.card h
            rw [staircase_card_eq] at this
            change 1=0 at this
            omega
          simp [hx,hn,staircase_card_eq]
      simpa using he.symm.trans hsum
    obtain ⟨a,b,c,hab,hac,hbc,hS⟩ := Finset.card_eq_three.mp hcard
    refine Or.inr ⟨a,b,c,hab,hac,hbc,fun x => ?_⟩
    have hm : P x≠⊥ ↔ x=a ∨ x=b ∨ x=c := by
      have := congrArg (fun s : Finset X => x∈s) hS
      simpa [S] using this
    by_cases hx : x=a ∨ x=b ∨ x=c
    · rw [if_pos hx]
      exact (h01 x).resolve_left (hm.mpr hx)
    · rw [if_neg hx]
      exact not_not.mp (fun h => hx (hm.mp h))

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem point_profiles (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a) :
    (∃c:Lˣ,∀x,pointLabel L phi d 3 lam x=if x=c then staircase 2 else ⊥) ∨
    (∃a b c:Lˣ,a≠b ∧ a≠c ∧ b≠c ∧ ∀x,
      pointLabel L phi d 3 lam x=if x=a ∨ x=b ∨ x=c then staircase 1 else ⊥) := by
  have hp := finite_profiles (fun x:fixedTorus phi d => pointLabel L phi d 3 lam x.val)
    (fun x => staircase_point_labels L phi d 3 lam hstairs x.val)
    (pointLabel_sum L phi d 3 lam)
  rcases hp with ⟨c,hc⟩ | ⟨a,b,c,hab,hac,hbc,hp⟩
  · refine Or.inl ⟨c.val,fun x => ?_⟩
    by_cases hx : x∈fixedTorus phi d
    · simpa only [Subtype.ext_iff] using hc ⟨x,hx⟩
    · rw [pointLabel_outside L phi d 3 lam x hx,if_neg]
      intro he; exact hx (he ▸ c.property)
  · refine Or.inr ⟨a.val,b.val,c.val,
      fun h => hab (Subtype.ext h),fun h => hac (Subtype.ext h),
      fun h => hbc (Subtype.ext h),fun x => ?_⟩
    by_cases hx : x∈fixedTorus phi d
    · simpa only [Subtype.ext_iff] using hp ⟨x,hx⟩
    · rw [pointLabel_outside L phi d 3 lam x hx,if_neg]
      rintro (he|he|he)
      · exact hx (he ▸ a.property)
      · exact hx (he ▸ b.property)
      · exact hx (he ▸ c.property)

theorem unequal_impossible (lam : ScalarLabels L phi d 3) (a b : ℕ)
    (hb : 0<b) (hba : b<a) :
    3≠Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L phi d 3 lam))*
      (a*(a+1)/2+b*(b+1)/2) := by
  intro h
  have := ActualScalarStaircaseDichotomyR6.unequal_rank_ge_four L phi d 3 lam
    (by omega) a b hb hba h
  omega

end Feit.ActualScalarRankThreeLabelsR6
