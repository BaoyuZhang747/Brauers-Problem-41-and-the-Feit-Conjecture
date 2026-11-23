import Feit.CyclotomicInertiaPrimeRemoval
import Mathlib.Data.Nat.Factorization.Basic

/-! A prime dividing the actual least conductor has nontrivial inertia on
the field. This follows from literal prime removal and conductor minimality,
without assuming a conductor/ramification correspondence. -/

noncomputable section
namespace Feit.CyclotomicConductorInertia
open NumberField IsCyclotomicExtension

theorem inertia_not_fixing_of_prime_dvd_conductor
    (F : IntermediateField ℚ ℂ) (hF : HasCyclotomicConductor F)
    (E : IntermediateField ℚ ℂ) [NumberField E]
    [IsCyclotomicExtension {conductor F} ℚ E] (hFE : F ≤ E)
    (p : ℕ) [Fact (Nat.Prime p)] (hpc : p ∣ conductor F)
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ¬ P.inertia Gal(E/ℚ) ≤ (IntermediateField.restrict hFE).fixingSubgroup := by
  have hc : 0 < conductor F := conductor_pos hF
  letI : NeZero (conductor F) := ⟨hc.ne'⟩
  have hp : p.Prime := Fact.out
  let k := (conductor F).factorization p - 1
  let m := ordCompl[p] (conductor F)
  have hmpos : 0 < m := Nat.ordCompl_pos p hc.ne'
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hk : k + 1 = (conductor F).factorization p :=
    Nat.sub_add_cancel (hp.factorization_pos_of_dvd hc.ne' hpc)
  have hn : conductor F = p ^ (k + 1) * m := by
    rw [hk]
    exact (Nat.ordProj_mul_ordCompl_eq_self (conductor F) p).symm
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hc.ne'
  intro hfix
  have hle := CyclotomicInertia.le_cyclotomicField_of_inertia_fixes
    (conductor F) E p P hn hm F hFE hfix
  exact hm (hpc.trans (conductor_dvd_cyclotomic_index hmpos hle))

end Feit.CyclotomicConductorInertia
