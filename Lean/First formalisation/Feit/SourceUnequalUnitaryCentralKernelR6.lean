import Feit.ClassicalCenterEmbeddingR6
import Feit.SourceUnequalCentralCharactersR6
import Feit.ConstituentCentralCharacterR6
import Feit.SourceStaircaseRankBoundsR6

/-! The actual whole-center character and kernel of every SU constituent
of the original unequal full Green character. The source odd-cardinality
and unequal-rank assumptions internally justify the scalar-center proof. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnequalUnitaryCentralKernelR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteUnitaryEigenKernelProfilesR3 SourceUnequalActualAdamsR6
open FullGreenFormulaCharactersR4 SourceUnequalCentralExponentR6
open SourceUnequalCentralCharactersR6 SourceUniformScalarArithmeticR6
open FiniteCyclicPowerKernelR6 ClassicalCenterEmbeddingR6 StandardUnitaryCenterEquivalenceR6
open DeterminantScalarTorusR5 CenteredStandardSpecialUnitaryR3
open CenteredStandardUnitaryGroupR3 QuadraticFiniteFieldTraceOneR2
open ScalarRootJoinCongruenceR3

theorem two_ne_zero_of_odd_card (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hq : Odd (Nat.card F)) : (2:K)≠0 := by
  intro h2
  obtain ⟨r,hr⟩ := hq
  have hm : Nat.card F=2*r+1 := by omega
  have hz := ScalarTorusCardinalityR3.card_cast_zero K F
  rw [hm] at hz
  push_cast at hz
  rw [h2,zero_mul,zero_add] at hz
  exact one_ne_zero hz

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : b<a) (t : ℤ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hbasis hJordan)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F+1) (-1) t)

local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := finite_extension F K hquad
  infer_instance
local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := finite_extension F K hquad
  infer_instance
local notation "N" => rank k a b
local notation "hn" => Nat.le_trans (Nat.le_succ 3)
  (SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hb hab)
local notation "h2" => two_ne_zero_of_odd_card F K hq
local notation "ρ" => unitaryCharacter h hbasis hJordan hGU F K L hquad e N (rank_pos ha hb)
  (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable)
local notation "E" => centralExponent (Nat.card F+1) k a b (-1) t

include hnormalized in
theorem centralCharacter_eq (χ : Irr (standardSU F K hquad N))
    (hAbove : Irr.LiesAbove (toGU F K hquad N) χ ρ)
    (z : Subgroup.center (standardSU F K hquad N)) :
    χ.realization.centralCharacter z=
      unitaryPsi F L p ψ K hquad e N (centerEquiv F K hquad N hn h2 z)^E := by
  let x := (centerEquiv F K hquad N hn h2 z).val
  let w := unitaryAmbientCenter F K hquad N x
  rw [ConstituentCentralCharacterR6.centralCharacter_eq (toGU F K hquad N) χ ρ hAbove z w
    (unitary_center_toGU F K hquad N hn h2 z)]
  apply Units.ext
  rw [OrdinaryIrreducibleCharacter.centralCharacter_coe_eq_character_div_degree,(ρ).realization_character,
    Units.val_zpow_eq_zpow_val]
  change ρ (ScalarPrimaryIndicesR6.standardScalar F K hquad N x)/((ρ).degree:ℂ)=
    ((ψ (unitaryUnitsEquiv F L K hquad e x).val).val:ℂ)^E
  rw [unitary_scalar_value F L p ψ k h2kp hq lam a b ha hb t h hbasis hJordan K hquad e hGU hstable hnormalized x]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ((ρ).degree_pos.ne'))

include hq hab hnormalized in
theorem central_kernel_card (χ : Irr (standardSU F K hquad N))
    (hAbove : Irr.LiesAbove (toGU F K hquad N) χ ρ) :
    Nat.card χ.realization.centralCharacter.ker=
      Nat.gcd (Nat.gcd N (Nat.card F+1)) (E).natAbs := by
  let : Finite K := finite_extension F K hquad
  rw [kernel_card_of_values (centerEquiv F K hquad N hn h2)
    (unitaryPsi F L p ψ K hquad e N) (unitaryPsi_injective F L p ψ K hquad e N)
    χ.realization.centralCharacter E
    (centralCharacter_eq F L p ψ k h2kp hq lam a b ha hb hab t h hbasis hJordan K hquad e hGU hstable hnormalized χ hAbove)]
  rw [← Nat.card_congr (centerEquiv F K hquad N hn h2).toEquiv,center_card F K hquad N hn h2]

end Feit.SourceUnequalUnitaryCentralKernelR6
