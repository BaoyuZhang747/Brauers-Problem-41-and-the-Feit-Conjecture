import Feit.GeneralLinearNonzeroTransitivityR6
import Mathlib.GroupTheory.PGroup

/-! A normal p-subgroup of a genuine full linear automorphism group is
trivial when p divides the finite natural module cardinality. The fixed
nonzero vector and the natural action transitivity are proved, not inputs. -/

noncomputable section
namespace Feit.GeneralLinearNormalPSubgroupR6

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V]
  (p : ℕ) [Fact p.Prime]

theorem normal_p_subgroup_eq_bot
    (P : Subgroup (LinearMap.GeneralLinearGroup K V)) [P.Normal]
    (hP : IsPGroup p P) (hp : p ∣ Nat.card V) : P=⊥ := by
  have hz : (0 : V) ∈ MulAction.fixedPoints P V := by
    intro g
    exact smul_zero g
  obtain ⟨v,hv,hv0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hp hz
  apply (Subgroup.eq_bot_iff_forall P).mpr
  intro a ha
  apply Units.ext
  apply LinearMap.ext
  intro y
  by_cases hy : y=0
  · subst y
    simp
  · obtain ⟨g,hg⟩ := GeneralLinearNonzeroTransitivityR6.exists_unit_smul K V
      (Ne.symm hv0) hy
    have hc : g⁻¹*a*g ∈ P := by
      simpa using (inferInstance : P.Normal).conj_mem a ha g⁻¹
    have hf : (g⁻¹*a*g) • v=v := hv ⟨g⁻¹*a*g,hc⟩
    have he := congrArg (fun z : V => g • z) hf
    have he' : a • (g • v)=g • v := by simpa [mul_smul] using he
    change a • y=y
    simpa only [hg] using he'

end Feit.GeneralLinearNormalPSubgroupR6
