import Feit.TypeA4PairSimpleParabolicCoordinatesR23
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Option

/-! The actual local minimal-parabolic index from original right-coset coordinates.
The ordinary quotient uses left cosets, so the exact equivalence inverts the
original representatives. No cardinality or normal-form premise is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimpleParabolicIndexR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairSimpleParabolicR23 TypeA4PairSimpleParabolicCoordinatesR23

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

def borelInSimpleParabolic (i : Fin 8) : Subgroup (simpleParabolic k i) :=
  (positiveB k).subgroupOf (simpleParabolic k i)

def rightCosetChart (i : Fin 8) (s : Option k) :
    Quotient (QuotientGroup.rightRel (borelInSimpleParabolic k i)) :=
  Quotient.mk _ ⟨rightRepresentative k i s, rightRepresentative_mem k i s⟩

theorem rightCosetChart_bijective (i : Fin 8) :
    Function.Bijective (rightCosetChart k i) := by
  constructor
  · intro s t h
    have hrel : QuotientGroup.rightRel (borelInSimpleParabolic k i)
        (⟨rightRepresentative k i s, rightRepresentative_mem k i s⟩ : simpleParabolic k i)
        ⟨rightRepresentative k i t, rightRepresentative_mem k i t⟩ := Quotient.exact h
    have hm := QuotientGroup.rightRel_apply.mp hrel
    change rightRepresentative k i t * (rightRepresentative k i s)⁻¹ ∈ positiveB k at hm
    exact (rightRepresentative_rel_iff k i s t).mp hm
  · intro q
    refine Quotient.inductionOn q ?_
    intro g
    obtain ⟨s, b, hb, he⟩ := (mem_simpleParabolic_right_iff k i g.val).mp g.prop
    refine ⟨s, ?_⟩
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change g.val * (rightRepresentative k i s)⁻¹ ∈ positiveB k
    rw [he, mul_inv_cancel_right]
    exact hb

def simpleCosetEquiv (i : Fin 8) :
    Option k ≃ (simpleParabolic k i) ⧸ (borelInSimpleParabolic k i) :=
  (Equiv.ofBijective (rightCosetChart k i) (rightCosetChart_bijective k i)).trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (borelInSimpleParabolic k i))

theorem simpleCosetEquiv_apply (i : Fin 8) (s : Option k) :
    simpleCosetEquiv k i s = Quotient.mk _
      ((⟨rightRepresentative k i s, rightRepresentative_mem k i s⟩ :
        simpleParabolic k i)⁻¹) := rfl

theorem simpleParabolic_index [Finite k] (i : Fin 8) :
    (borelInSimpleParabolic k i).index = Nat.card k + 1 := by
  change Nat.card ((simpleParabolic k i) ⧸ (borelInSimpleParabolic k i)) = _
  rw [← Nat.card_congr (simpleCosetEquiv k i)]
  letI := Fintype.ofFinite k
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]

theorem simpleParabolic_card [Finite k] (i : Fin 8) :
    Nat.card (simpleParabolic k i) = (Nat.card k + 1) * Nat.card (positiveB k) := by
  let e : borelInSimpleParabolic k i ≃* positiveB k :=
    Subgroup.subgroupOfEquivOfLe (positiveB_le_simpleParabolic k i)
  have h := (borelInSimpleParabolic k i).card_mul_index
  rw [Nat.card_congr e.toEquiv, simpleParabolic_index] at h
  exact h.symm.trans (Nat.mul_comm _ _)

end Feit.TypeA4PairSimpleParabolicIndexR23
