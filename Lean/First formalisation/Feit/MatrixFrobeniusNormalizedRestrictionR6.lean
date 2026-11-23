import Feit.MatrixFrobeniusWordActionR6

/-! The same normalized finite-word generator, its actual ambient Frobenius root,
and its actual restriction to fixed matrices. No faithfulness or outer-image
identification is asserted. -/
noncomputable section
namespace Feit.MatrixFrobeniusNormalizedRestrictionR6
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusFixedActionsR6 MatrixFrobeniusWordActionR6

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem linear_normalized (f : ℕ) (hf : 0<f)
    (E : Subgroup (LinearGraphFieldWordsR6.Outer f))
    (hno : LinearGraphFieldWordsR6.graph f∉E) :
    ∃ d : ℕ, d≤1 ∧
      (linearRoot I L p d (f/Nat.card E))^(Nat.card E)=coefficientFrobenius I L p f ∧
      E.map (linearWordAction I L p f hf)=
        Subgroup.zpowers (linearRootOnFixed I L p f d (f/Nat.card E)) ∧
      (linearRootOnFixed I L p f d (f/Nat.card E))^(Nat.card E)=1 := by
  obtain ⟨d,hd,hE,ho,he⟩ := LinearNoGraphGeneratorR6.generator f hf E hno
  have hkr := (LinearNoGraphGeneratorR6.step_relations f hf E hno).2.2.1
  refine ⟨d,hd,linearRoot_power I L p d _ _ f he hkr,?_,?_⟩
  · conv_lhs => rw [hE]
    rw [MonoidHom.map_zpowers,linearWordAction_word]
  · have hp := pow_orderOf_eq_one (LinearGraphFieldWordsR6.word f d (f/Nat.card E))
    rw [ho] at hp
    have hm := congrArg (linearWordAction I L p f hf) hp
    simpa only [map_pow,map_one,linearWordAction_word] using hm

theorem unitary_normalized (f : ℕ) (hf : 0<f)
    (E : Subgroup (UnitaryNoGraphOrderR6.Outer f))
    (hno : UnitaryNoGraphOrderR6.graph f∉E) :
    Odd (Nat.card E) ∧
      (unitaryRoot I L p (f/Nat.card E))^(Nat.card E)=unitaryRoot I L p f ∧
      E.map (unitaryWordAction I L p f)=
        Subgroup.zpowers (unitaryRootOnFixed I L p f (f/Nat.card E)) ∧
      (unitaryRootOnFixed I L p f (f/Nat.card E))^(Nat.card E)=1 := by
  have hr := UnitaryNoGraphOrderR6.subgroup_card_odd f hf E hno
  have hkr := (UnitaryNoGraphOrderR6.step_relations f hf E hno).2.2.1
  refine ⟨hr,unitaryRoot_power I L p _ _ f hr hkr,
    unitary_subgroup_image I L p f hf E hno,?_⟩
  have ho := (UnitaryNoGraphGeneratorR6.generator_mem_order f hf E hno).2
  have hp := pow_orderOf_eq_one
    (UnitaryNoGraphOrderR6.field f^((f/Nat.card E)*(Nat.card E+1)))
  rw [ho] at hp
  have hm := congrArg (unitaryWordAction I L p f) hp
  rw [map_pow,map_one,unitaryWordAction_field_power,
    ←unitaryRootOnFixed_normalized I L p f (f/Nat.card E) (Nat.card E) hkr] at hm
  exact hm

end Feit.MatrixFrobeniusNormalizedRestrictionR6
