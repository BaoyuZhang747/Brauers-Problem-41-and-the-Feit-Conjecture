import Feit.Conductor
import Mathlib.Data.Nat.Totient

/-! # Exact conductors of odd cyclotomic fields

Containment at the least conductor and divisibility in the original index
give equality of the cyclotomic fields. The totient degree formula rules out
any decrease in an odd index. This includes the index one.
-/

noncomputable section

namespace Feit.ConductorWidth

theorem conductor_cyclotomic_of_odd {n : ℕ} (hn : Odd n) :
    conductor (cyclotomicField n) = n := by
  let K := cyclotomicField n
  have hK : HasCyclotomicConductor K := ⟨n, hn.pos, le_rfl⟩
  have hc : 0 < conductor K := conductor_pos hK
  have hd : conductor K ∣ n := conductor_dvd_cyclotomic_index hn.pos le_rfl
  have hfields : cyclotomicField (conductor K) = cyclotomicField n :=
    le_antisymm (cyclotomicField_le_of_dvd hd) (le_cyclotomicField_conductor hK)
  letI : NeZero n := ⟨hn.pos.ne'⟩
  letI : NeZero (conductor K) := ⟨hc.ne'⟩
  have hdegree : (conductor K).totient = n.totient := by
    rw [← cyclotomicField_finrank, ← cyclotomicField_finrank, hfields]
  exact (Nat.eq_or_eq_of_totient_eq_totient hd hdegree).resolve_right
    (fun h => hn.not_two_dvd_nat ⟨conductor K, h.symm⟩)

end Feit.ConductorWidth
