import Feit.CyclicCocycleTheorem
import Feit.CyclotomicFourthRootAction

/-! Source hypotheses giving a cyclic two-primary scalar action. -/

noncomputable section
namespace Feit.CyclotomicCyclicAction

theorem twoPrimary_range_isCyclic_of_odd {Γ : Type*} [CommGroup Γ]
    {m : ℕ} (hm : Odd m) (u : Γ →* (ZMod m)ˣ) :
    IsCyclic (ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction m) u).range := by
  have hnot : ¬ 2 ∣ m := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hf : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
  let φ := ScalarCocycle.twoPrimaryReduction m
  have hcyc : IsCyclic (ZMod (2 ^ m.factorization 2))ˣ := by
    rw [hf, pow_zero]
    infer_instance
  let := hcyc
  exact inferInstance

theorem twoPrimary_range_isCyclic_of_I_mem
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    {m : ℕ} [NeZero m] {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ m) :
    IsCyclic ((ZMod.unitsMap (Nat.ordProj_dvd m 2)).comp
      (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ)).range := by
  let d := 2 ^ m.factorization 2
  have hd : d ∣ m := Nat.ordProj_dvd m 2
  have hη : IsPrimitiveRoot (ζ ^ (m / d)) d :=
    CyclotomicPrimaryAction.primitive_divisor_power (NeZero.pos m) hd hζ
  let : NeZero d := ⟨pow_ne_zero _ (by decide)⟩
  have he : (ZMod.unitsMap (Nat.ordProj_dvd m 2)).comp
      (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ) =
      CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hη := by
    exact CyclotomicPrimaryAction.action_power_compatibility
      (IntermediateField.restrict hK) hd hζ hη (m / d) rfl
  rw [he]
  exact CyclotomicFourthRootAction.action_range_isCyclic_of_I_mem K hK hI
    (m.factorization 2) hη

end Feit.CyclotomicCyclicAction
