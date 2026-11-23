import Feit.SourceScalarNormalizationR6
import Feit.ActualSourceScalarLabelsR5

/-! Construct the manuscript scalar exponent from actual Frobenius stability
of the original root coset. The same fixed psi and original scalar are retained;
no normalization, exponential-parameter equation or character input is supplied.
Source: uniform_staircases.tex 33--36; unequal_staircases.tex 35--42. -/

noncomputable section
namespace Feit.SourceStableCosetParameterR6
open OrdinaryUniformRootCosetR6 ScalarRootJoinCongruenceR3
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (L : Type*) [Field L] (p : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀ x, phi x=x^Q)
  (k : ℕ) [NeZero k] (c : Lˣ) (hstable : Stable phi k c)

include hphi hstable in
theorem exists_parameter :
    ∃ t : ℤ, 0≤t ∧ t<(k:ℤ) ∧ (psi c).val^(Q-1)=primitiveUnit k^t := by
  have hmem := (stable_iff phi k c).mp hstable
  have he : c⁻¹*phi c=c^(Q-1) := by
    rw [hphi,zpow_sub,zpow_one]
    group
  have hp : (c^(Q-1))^k=1 := by
    change (c⁻¹*phi c)^k=1 at hmem
    simpa only [he] using hmem
  have hz : ((psi c).val^(Q-1))^k=1 := by
    have hm := congrArg (fun x : Lˣ => (psi x).val) hp
    simpa only [map_pow,map_zpow,map_one,Subgroup.coe_pow,Subgroup.coe_zpow,
      Subgroup.coe_one] using hm
  have hz' : (((psi c).val^(Q-1):ℂˣ):ℂ)^k=1 := by
    exact congrArg Units.val hz
  have hroot : IsPrimitiveRoot ((primitiveUnit k:ℂˣ):ℂ) k :=
    IsPrimitiveRoot.coe_units_iff.mpr (primitiveUnit_primitive (NeZero.pos k))
  obtain ⟨t,ht,heq⟩ := hroot.eq_pow_of_pow_eq_one hz'
  refine ⟨(t:ℤ),by omega,by exact_mod_cast ht,?_⟩
  rw [zpow_natCast]
  exact (Units.ext heq).symm

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

theorem linear_exists_parameter (hstable : Stable (scalarFrobenius F L) k c) :
    ∃ t : ℤ, 0≤t ∧ t<(k:ℤ) ∧
      (psi c).val^((Nat.card F:ℤ)-1)=primitiveUnit k^t :=
  exists_parameter L p psi (scalarFrobenius F L) (Nat.card F:ℤ)
    (linear_power F L) k c hstable

theorem unitary_exists_parameter (hstable : Stable (inverseFrobenius F L) k c) :
    ∃ t : ℤ, 0≤t ∧ t<(k:ℤ) ∧
      (psi c).val^(-(Nat.card F:ℤ)-1)=primitiveUnit k^t :=
  exists_parameter L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
    (unitary_power F L) k c hstable

end Feit.SourceStableCosetParameterR6
