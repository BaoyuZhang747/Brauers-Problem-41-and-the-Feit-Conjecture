import Feit.CommonBoundedLinearEvaluationStabilityR6
import Feit.FiniteTorusCharacterFourierR3

/-! The literal common-bound polynomial restriction preserves actual finite
torus Fourier powers. The same original torus character appears on both
sides, retaining every genuine character value and the total-degree sign. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedLinearFourierR6
open MvPolynomial FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open CommonBoundedLinearIndexRestrictionR6 CommonBoundedLinearEvaluationStabilityR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (N r : ℕ) (hr : r ≤ N)

@[simp] theorem truncate_C (z : ℂ) : truncatePolynomial F L N r hr (C z) = C z := by
  simp [truncatePolynomial]

theorem truncate_X_at (o : LinearOrbits F L r) (k : Fin N) :
    truncatePolynomial F L N r hr (X (inclusion F L N r hr o,k)) =
      if hk : k.val < r then X (o,⟨k.val,hk⟩) else 0 := by
  rw [truncatePolynomial, RingHom.comp_apply,
    MultialphabetHLAlphabetRestrictionR6.restrict_X_at _ (inclusion F L N r hr).injective]
  exact MultialphabetHLVariableStabilityR6.truncate_X r N (o,k)

theorem truncate_orbitPower (o : LinearOrbits F L r) (k : ℕ) (hk : 0 < k) :
    truncatePolynomial F L N r hr
      (orbitPower (R := ℂ) (scalarFrobenius F L) N (inclusion F L N r hr o) k) =
      orbitPower (scalarFrobenius F L) r o k := by
  unfold orbitPower
  rw [map_sum]
  symm
  apply Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr)
  · intro i hi
    have hnot : ¬ i.val < r := by
      intro hlt
      apply hi
      exact ⟨⟨i.val,hlt⟩,Fin.ext rfl⟩
    rw [map_pow, truncate_X_at, dif_neg hnot, zero_pow (Nat.ne_of_gt hk)]
  · intro i
    rw [map_pow, truncate_X_at]
    simp only [Fin.val_castLE, dif_pos i.isLt]

set_option maxHeartbeats 400000 in
theorem truncate_fourierPower (d : ℕ) (hd : 0 < d) (hdr : d ≤ r)
    [Fintype (fixedTorus (scalarFrobenius F L) d)]
    (ξ : fixedTorus (scalarFrobenius F L) d →* ℂˣ) :
    truncatePolynomial F L N r hr
      (fourierPower (scalarFrobenius F L) N d hd (hdr.trans hr) ξ) =
      fourierPower (scalarFrobenius F L) r d hd hdr ξ := by
  unfold fourierPower
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, truncate_C, map_sum]
  apply congrArg (fun z => C ((-1 : ℂ)^(d-1)) * z)
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun z => C (ξ x : ℂ) * z)
  let o := scalarOrbit (scalarFrobenius F L) r d hd hdr x
  have ho : inclusion F L N r hr o = scalarOrbit (scalarFrobenius F L) N d hd (hdr.trans hr) x :=
    Subtype.ext rfl
  have hdvd : degree (scalarFrobenius F L).toEquiv o ∣ d :=
    BoundedOrbitFixedPointSumR3.fixedOrbit_degree_dvd (scalarFrobenius F L).toEquiv r d hd hdr x
  have hpos : 0 < d / degree (scalarFrobenius F L).toEquiv o :=
    Nat.div_pos (Nat.le_of_dvd hd hdvd) o.property.1
  rw [← ho]
  exact truncate_orbitPower F L N r hr o _ hpos

end Feit.CommonBoundedLinearFourierR6
