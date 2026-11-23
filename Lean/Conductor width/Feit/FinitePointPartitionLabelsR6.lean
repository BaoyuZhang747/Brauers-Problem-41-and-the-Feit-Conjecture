import Feit.SourceScalarDualOrbitsR5
import Feit.BoundedOrbitFixedPointSumR3
import Feit.MatrixPrimarySupportR3

/-!
Partitions on an actual finite permutation set and its bounded orbit labels.
The degree bound of every nonempty label follows from its actual total size.
This permits rank zero and will package the marked outside and middle labels
without supplying any orbit allocation or a positive middle dimension.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FinitePointPartitionLabelsR6
open BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance pointFintype : Fintype X := Fintype.ofFinite _
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance boundedFinite (n : ℕ) : Finite (BoundedOrbits f n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype (n : ℕ) : Fintype (BoundedOrbits f n) := Fintype.ofFinite _

abbrev Labels (n : ℕ) :=
  {lam : BoundedOrbits f n → YoungDiagram // ∑o,degree f o*(lam o).card=n}

def extend {n : ℕ} (lam : Labels f n) (o : Orbits f) : YoungDiagram :=
  if h : 0<orbitDegree f o ∧ orbitDegree f o≤n then lam.val ⟨o,h⟩ else ⊥

@[simp] theorem extend_apply {n : ℕ} (lam : Labels f n) (o : BoundedOrbits f n) :
    extend f lam o.val=lam.val o := by
  simp only [extend,dif_pos o.property]
  exact congrArg lam.val (Subtype.ext rfl)

def points {n : ℕ} (lam : Labels f n) (x : X) : YoungDiagram :=
  extend f lam (Quotient.mk _ x)

theorem points_invariant {n : ℕ} (lam : Labels f n) (x : X) :
    points f lam (f x)=points f lam x := by
  apply congrArg (extend f lam)
  apply Quotient.sound
  exact (show f.SameCycle x (f x) from ⟨1,by simp⟩).symm

theorem extend_weighted_sum {n : ℕ} (lam : Labels f n) :
    ∑o:Orbits f,orbitDegree f o*(extend f lam o).card=n := by
  have he : (∑o:BoundedOrbits f n,degree f o*(lam.val o).card)=
      ∑o:Orbits f,orbitDegree f o*(extend f lam o).card := by
    apply Fintype.sum_of_injective (fun o : BoundedOrbits f n => o.val)
      Subtype.val_injective
    · intro o ho
      have hn : ¬(0<orbitDegree f o ∧ orbitDegree f o≤n) := fun h => ho ⟨⟨o,h⟩,rfl⟩
      simp only [extend,dif_neg hn]
      rfl
    · intro o
      simp only [extend_apply]
      rfl
  exact he.symm.trans lam.property

variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)

def descend : Orbits f → YoungDiagram := Quotient.lift P
  (fun _ _ h => FiniteTorusDualOrbitsR3.invariant_sameCycle f P hP h)

@[simp] theorem descend_mk (x : X) : descend f P hP (Quotient.mk _ x)=P x := rfl

theorem descend_weighted_sum :
    ∑o:Orbits f,orbitDegree f o*(descend f P hP o).card=∑x:X,(P x).card := by
  calc
    _ = ∑o:Orbits f,∑x:{x:X // Quotient.mk _ x=o},(P x.val).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← orbit_fiber_card f o]
      have he (x : {x:X // Quotient.mk _ x=o}) : P x.val=descend f P hP o :=
        congrArg (descend f P hP) x.property
      simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card,Nat.cast_id]
    _ = _ := Fintype.sum_fiberwise (fun x:X => (Quotient.mk _ x:Orbits f))
      (fun x => (P x).card)

theorem orbitDegree_pos (o : Orbits f) : 0<orbitDegree f o := by
  have : Nonempty {x:X // Quotient.mk _ x=o} := ⟨⟨o.out,Quotient.out_eq o⟩⟩
  rw [← orbit_fiber_card f o]
  exact Nat.card_pos

theorem support_bound (o : Orbits f) (ho : (descend f P hP o).card≠0) :
    orbitDegree f o≤∑x:X,(P x).card := by
  have ht := Finset.single_le_sum (f:=fun i:Orbits f => orbitDegree f i*(descend f P hP i).card)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [descend_weighted_sum] at ht
  have hc : 0<(descend f P hP o).card := Nat.pos_of_ne_zero ho
  exact (Nat.le_mul_of_pos_right _ hc).trans ht

theorem bounded_weighted_sum :
    ∑o:BoundedOrbits f (∑x:X,(P x).card),degree f o*(descend f P hP o.val).card=
      ∑x:X,(P x).card := by
  calc
    _ = ∑o:Orbits f,orbitDegree f o*(descend f P hP o).card := by
      apply Fintype.sum_of_injective (fun o : BoundedOrbits f (∑x:X,(P x).card) => o.val)
        Subtype.val_injective
      · intro o ho
        have hz : (descend f P hP o).card=0 := by
          by_contra hn
          exact ho ⟨⟨o,orbitDegree_pos f o,support_bound f P hP o hn⟩,rfl⟩
        rw [hz,mul_zero]
      · intro o
        rfl
    _ = _ := descend_weighted_sum f P hP

def labels : Labels f (∑x:X,(P x).card) :=
  ⟨fun o => descend f P hP o.val,bounded_weighted_sum f P hP⟩

theorem points_labels : points f (labels f P hP)=P := by
  funext x
  unfold points extend
  split_ifs with h
  · rfl
  · have hz : (P x).card=0 := by
      by_contra hn
      exact h ⟨orbitDegree_pos f _,support_bound f P hP _ hn⟩
    exact ((MatrixPrimarySupportR3.diagram_card_eq_zero _).mp hz).symm

theorem points_sum {n : ℕ} (lam : Labels f n) : ∑x:X,(points f lam x).card=n := by
  rw [← descend_weighted_sum f (points f lam) (points_invariant f lam)]
  have he : descend f (points f lam) (points_invariant f lam)=extend f lam := by
    funext o
    induction o using Quotient.inductionOn with
    | h x => rfl
  rw [he,extend_weighted_sum]

end Feit.FinitePointPartitionLabelsR6
