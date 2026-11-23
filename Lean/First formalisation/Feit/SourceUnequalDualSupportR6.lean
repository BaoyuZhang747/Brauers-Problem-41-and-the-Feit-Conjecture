import Feit.FiniteTwoColourWeightedValuesR6
import Feit.FiniteDualSupportAdamsR6
import Feit.SourceUnequalNilpotentPartitionR6
import Feit.FiniteSchurAdamsCoordinatesR6
import Feit.PartitionShapeEquivalenceR3

/-! Genuine same-psi unequal dual support and its weighted row-sum shape.
The two colours descend from the nested source cosets with proved degree
mass k each. The actual Schur Adams product's weighted shape is the full
covector k*(delta_a+delta_b), retaining the original centered strings. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalDualSupportR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open SourceScalarDualOrbitsR5 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 FiniteTwoColourWeightedValuesR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open FiniteHomogeneousSymmetricR3 FiniteSchurMonomialSupportR6
open PartitionShapeEquivalenceR3 SourceUnequalNilpotentPartitionR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

local notation "N" => rank k a b

local instance scalarBoundedFinite : Finite
    (BoundedPermutationOrbitsR3.BoundedOrbits (torusAutomorphism φ (N).factorial).toEquiv N) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance scalarBoundedFintype : Fintype
    (BoundedPermutationOrbitsR3.BoundedOrbits (torusAutomorphism φ (N).factorial).toEquiv N) :=
  Fintype.ofFinite _

def dualLabel : Labels φ (N).factorial ℂ N :=
  labelsEquiv F L p ψ φ Q hφ hQ (N).factorial (Nat.factorial_pos N) N
    (labels φ k lam hstable F p ψ h2kp a b ha hb)

local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb

theorem dual_value_sum (g : YoungDiagram → ℕ) (hg : g ⊥=0) :
    (∑o : BoundedDualOrbits φ (N).factorial ℂ N,
      degree φ (N).factorial ℂ N o * g ((ξ).val o)) =
        k*g (staircase a)+k*g (staircase b) := by
  let e := boundedOrbitEquiv F L p ψ φ Q hφ hQ (N).factorial (Nat.factorial_pos N) N
  rw [← Equiv.sum_comp e (fun o => degree φ (N).factorial ℂ N o*g ((ξ).val o))]
  simp only [e,dualLabel,labelsEquiv_apply,boundedOrbitEquiv_degree]
  exact bounded_value_sum φ k lam hstable F p ψ h2kp a b ha hb g hg

theorem support_shape (o : Support φ (N).factorial N ξ) :
    (ξ).val o.val=staircase a ∨ (ξ).val o.val=staircase b := by
  let e := boundedOrbitEquiv F L p ψ φ Q hφ hQ (N).factorial (Nat.factorial_pos N) N
  obtain ⟨u,hu⟩ := e.surjective o.val
  have ho := o.property
  rw [← hu] at ho ⊢
  change (labelsEquiv F L p ψ φ Q hφ hQ (N).factorial (Nat.factorial_pos N) N _).val
      (e u)≠⊥ at ho
  rw [labelsEquiv_apply] at ho
  change (labelsEquiv F L p ψ φ Q hφ hQ (N).factorial (Nat.factorial_pos N) N _).val
      (e u)=staircase a ∨ _
  simpa only [e,dualLabel,labelsEquiv_apply] using
    label_eq_one_of_two φ k lam hstable F p ψ h2kp a b ha hb u ho

theorem support_value_sum (g : YoungDiagram → ℕ) (hg : g ⊥=0) :
    (∑o : Support φ (N).factorial N ξ,
      supportDegree φ (N).factorial N ξ o*g ((ξ).val o.val)) =
        k*g (staircase a)+k*g (staircase b) := by
  calc
    _ = ∑o : BoundedDualOrbits φ (N).factorial ℂ N,
        degree φ (N).factorial ℂ N o*g ((ξ).val o) := by
      apply Fintype.sum_of_injective (fun o : Support φ (N).factorial N ξ => o.val)
        Subtype.val_injective
      · intro o ho
        have hz : (ξ).val o=⊥ := by
          by_contra hn
          exact ho ⟨⟨o,hn⟩,rfl⟩
        rw [hz,hg,mul_zero]
      · intro o
        rfl
    _ = _ := dual_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb g hg

theorem support_degree_sum :
    (∑o : Support φ (N).factorial N ξ,supportDegree φ (N).factorial N ξ o)=2*k := by
  have hs := support_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
    (fun μ => if μ=⊥ then 0 else 1) (by simp)
  simp only [if_neg (OrdinaryUniformTorusLabelR6.staircase_ne_bot ha),
    if_neg (OrdinaryUniformTorusLabelR6.staircase_ne_bot hb),Nat.mul_one] at hs
  have he : (∑o : Support φ (N).factorial N ξ,
      supportDegree φ (N).factorial N ξ o*(if (ξ).val o.val=⊥ then 0 else 1)) =
      ∑o : Support φ (N).factorial N ξ,supportDegree φ (N).factorial N ξ o := by
    apply Finset.sum_congr rfl
    intro o _
    rw [if_neg o.property,Nat.mul_one]
  rw [he] at hs
  omega

theorem support_first_colour_degree (hab : a≠b) :
    (∑o : Support φ (N).factorial N ξ,
      if (ξ).val o.val=staircase a then supportDegree φ (N).factorial N ξ o else 0)=k := by
  have hneq := staircase_ne_of_ne hab
  have hbot : (⊥:YoungDiagram)≠staircase a :=
    (OrdinaryUniformTorusLabelR6.staircase_ne_bot ha).symm
  have hs := support_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
    (fun μ => if μ=staircase a then 1 else 0) (by simp only [if_neg hbot])
  simpa only [ite_true,if_pos rfl,if_neg hneq.symm,mul_ite,Nat.mul_one,
    Nat.mul_zero,Nat.add_zero] using hs

theorem support_second_colour_degree (hab : a≠b) :
    (∑o : Support φ (N).factorial N ξ,
      if (ξ).val o.val=staircase b then supportDegree φ (N).factorial N ξ o else 0)=k := by
  have hneq := staircase_ne_of_ne hab
  have hbot : (⊥:YoungDiagram)≠staircase b :=
    (OrdinaryUniformTorusLabelR6.staircase_ne_bot hb).symm
  have hs := support_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
    (fun μ => if μ=staircase b then 1 else 0) (by simp only [if_neg hbot])
  simpa only [ite_true,if_pos rfl,if_neg hneq,mul_ite,Nat.mul_one,
    Nat.mul_zero,Nat.zero_add] using hs

theorem support_rows_sum (i : ℕ) :
    (∑o : Support φ (N).factorial N ξ,
      supportDegree φ (N).factorial N ξ o*((ξ).val o.val).rowLen i)=
        k*((a-i)+(b-i)) := by
  have hs := support_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
    (fun μ => μ.rowLen i) (by
      apply eq_of_forall_lt_iff
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen]
      simp)
  simpa only [staircase_rowLen,Nat.mul_add] using hs

theorem support_selfTranspose (o : Support φ (N).factorial N ξ) :
    ((ξ).val o.val).transpose=(ξ).val o.val := by
  rcases support_shape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o with he|he
  · rw [he,staircase_transpose]
  · rw [he,staircase_transpose]

variable (n : ℕ) (hn : a≤n) (hba : b≤a)

include hn hba in
theorem support_height (o : Support φ (N).factorial N ξ) :
    ((ξ).val o.val).colLen 0≤n := by
  rcases support_shape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o with he|he
  · rw [he,← YoungDiagram.rowLen_transpose,staircase_transpose,staircase_rowLen,
      Nat.sub_zero]
    exact hn
  · rw [he,← YoungDiagram.rowLen_transpose,staircase_transpose,staircase_rowLen,
      Nat.sub_zero]
    exact hba.trans hn

def supportShape (o : Support φ (N).factorial N ξ) : Shapes n ((ξ).val o.val).card :=
  ofBounded ⟨⟨(ξ).val o.val,rfl⟩,
    support_height F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hn hba o⟩

theorem weightedShape_diagram :
    diagram (weightedShape (supportDegree φ (N).factorial N ξ)
      (fun o => ((ξ).val o.val).card)
      (supportShape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hn hba)) =
        unequalPartition k a b := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen,
    diagram_rowLen,unequalPartition_rowLen k a b hba]
  split_ifs with hi
  · change j<(∑o : Support φ (N).factorial N ξ,
      supportDegree φ (N).factorial N ξ o*((ξ).val o.val).rowLen i) ↔ _
    rw [support_rows_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb]
  · have hai : a ≤ i := hn.trans (Nat.le_of_not_gt hi)
    rw [Nat.sub_eq_zero_of_le hai,Nat.sub_eq_zero_of_le (hba.trans hai),
      Nat.add_zero,Nat.mul_zero]

end Feit.SourceUnequalDualSupportR6
