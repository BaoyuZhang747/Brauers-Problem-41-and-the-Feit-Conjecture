import Feit.SourceStaircaseAllocationR2
import Feit.WeightedStaircaseAllocationR6
import Mathlib.Data.Fintype.BigOperators

/-! Positive orbit-degree replication of the already proved literal unequal
allocation theorem. Every contained residual is allowed. The budget and
dominance force one corner removal in each large copy and none in each small
copy; the result is not a support assumption. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.WeightedMixedStaircaseAllocationR6
open StaircaseYoungDiagramsR2 WeightedStaircaseAllocationR6

variable {O P : Type*} [Fintype O] [Fintype P]

def copiesEquiv (w : O → ℕ) {k : ℕ} (hk : (∑o,w o)=k) :
    (Σo,Fin (w o)) ≃ Fin k :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using hk)

theorem sum_copies (w : O → ℕ) {k : ℕ} (hk : (∑o,w o)=k) (f : O → ℕ) :
    (∑j : Fin k,f ((copiesEquiv w hk).symm j).1)=∑o,w o*f o := by
  rw [(copiesEquiv w hk).symm.sum_comp (fun x : Σo,Fin (w o) => f x.1)]
  simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id]

theorem allocation_of_containment (w : O → ℕ) (v : P → ℕ)
    (hw : ∀o,0<w o) (hv : ∀o,0<v o) {a b k : ℕ} (hba : b<a)
    (hwk : (∑o,w o)=k) (hvk : (∑o,v o)=k)
    (σ : O → YoungDiagram) (τ : P → YoungDiagram)
    (hσ : ∀o,σ o≤staircase a) (hτ : ∀o,τ o≤staircase b)
    (hbudget : (∑o,w o*removed (staircase a) (σ o))+
      (∑o,v o*removed (staircase b) (τ o))=k)
    (hdom : DominatesParts
      (fun i => weightedTranspose w σ i+weightedTranspose v τ i) (sourceParts a b k)) :
    (∀o,removed (staircase a) (σ o)=1 ∧ σ o=residual a) ∧
      (∀o,removed (staircase b) (τ o)=0 ∧ τ o=staircase b) := by
  let σ' : Fin k → YoungDiagram := fun j => σ ((copiesEquiv w hwk).symm j).1
  let τ' : Fin k → YoungDiagram := fun j => τ ((copiesEquiv v hvk).symm j).1
  have hsum : transposeSum σ' τ' =
      fun i => weightedTranspose w σ i+weightedTranspose v τ i := by
    funext i
    change (∑j : Fin k,(σ ((copiesEquiv w hwk).symm j).1).transpose.rowLen i)+
      (∑j : Fin k,(τ ((copiesEquiv v hvk).symm j).1).transpose.rowLen i)=_
    rw [sum_copies w hwk (fun o => (σ o).transpose.rowLen i),
      sum_copies v hvk (fun o => (τ o).transpose.rowLen i)]
    rfl
  have hbgt : (∑j,removed (staircase a) (σ' j))+
      (∑j,removed (staircase b) (τ' j))=k := by
    change (∑j : Fin k,removed (staircase a) (σ ((copiesEquiv w hwk).symm j).1))+
      (∑j : Fin k,removed (staircase b) (τ ((copiesEquiv v hvk).symm j).1))=k
    rw [sum_copies w hwk (fun o => removed (staircase a) (σ o)),
      sum_copies v hvk (fun o => removed (staircase b) (τ o))]
    exact hbudget
  have hall := StaircaseYoungDiagramsR2.allocation_of_containment hba σ' τ'
    (fun j => hσ _) (fun j => hτ _) hbgt (by rw [hsum]; exact hdom)
  constructor
  · intro o
    simpa only [σ',Equiv.symm_apply_apply] using
      hall.1 (copiesEquiv w hwk ⟨o,⟨0,hw o⟩⟩)
  · intro o
    simpa only [τ',Equiv.symm_apply_apply] using
      hall.2 (copiesEquiv v hvk ⟨o,⟨0,hv o⟩⟩)

theorem subtype_sum_indicator (c : O → Prop) [DecidablePred c] (f : O → ℕ) :
    (∑o : {o // c o},f o.val)=∑o,if c o then f o else 0 := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro o ho
    have hn : ¬c o := fun hc => ho ⟨⟨o,hc⟩,rfl⟩
    exact if_neg hn
  · intro o
    exact (if_pos o.property).symm

theorem coloured_allocation (w : O → ℕ) (hw : ∀o,0<w o)
    (c : O → Prop) [DecidablePred c] {a b k : ℕ} (hba : b<a)
    (hc : (∑o,if c o then w o else 0)=k)
    (hnc : (∑o,if ¬c o then w o else 0)=k)
    (σ : O → YoungDiagram) (hσ : ∀o,σ o≤staircase (if c o then a else b))
    (hbudget : (∑o,w o*removed (staircase (if c o then a else b)) (σ o))=k)
    (hdom : DominatesParts (weightedTranspose w σ) (sourceParts a b k)) :
    ∀o,σ o=if c o then residual a else staircase b := by
  have hsum (f : O → ℕ) :
      (∑o : {o // c o},f o.val)+(∑o : {o // ¬c o},f o.val)=∑o,f o :=
    Fintype.sum_subtype_add_sum_subtype c f
  have hbgt : (∑o : {o // c o},w o.val*removed (staircase a) (σ o.val))+
      (∑o : {o // ¬c o},w o.val*removed (staircase b) (σ o.val))=k := by
    have hh := hsum (fun o => w o*removed (staircase (if c o then a else b)) (σ o))
    have hyes (o : {o // c o}) : (if c o.val then a else b)=a := if_pos o.property
    have hno (o : {o // ¬c o}) : (if c o.val then a else b)=b := if_neg o.property
    simpa only [hyes,hno,hbudget] using hh
  have hrows : (fun i =>
      weightedTranspose (fun o : {o // c o} => w o.val) (fun o => σ o.val) i+
      weightedTranspose (fun o : {o // ¬c o} => w o.val) (fun o => σ o.val) i)=
        weightedTranspose w σ := funext fun i => hsum (fun o => w o*(σ o).transpose.rowLen i)
  have hall := allocation_of_containment
    (fun o : {o // c o} => w o.val) (fun o : {o // ¬c o} => w o.val)
    (fun o => hw o.val) (fun o => hw o.val) hba
    ((subtype_sum_indicator c w).trans hc)
    ((subtype_sum_indicator (fun o => ¬c o) w).trans hnc)
    (fun o => σ o.val) (fun o => σ o.val)
    (fun o => by simpa only [if_pos o.property] using hσ o.val)
    (fun o => by simpa only [if_neg o.property] using hσ o.val)
    hbgt (by rw [hrows]; exact hdom)
  intro o
  by_cases ho : c o
  · rw [if_pos ho]
    exact (hall.1 ⟨o,ho⟩).2
  · rw [if_neg ho]
    exact (hall.2 ⟨o,ho⟩).2

end Feit.WeightedMixedStaircaseAllocationR6
