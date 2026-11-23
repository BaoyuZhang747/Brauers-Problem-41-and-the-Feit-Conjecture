import Feit.SourceUniformAllConstituentFieldsR6
import Feit.FiniteAdditiveCharacterFieldR2

/-! The uniform source field special cases, for the original lambda and same
psi. At p=2 every actual original restriction constituent has field Q(zeta_r).
At r<=2 the actual beta selected in the fixed centered pair has field Q(zeta_p).
The literal total eta/rho multiplicity-one assertion remains an OPEN manuscript
obligation. No total multiplicity, all-pairs selection, or full Proposition 6.2
is supplied or promoted. The small-conductor reduction is elementary and uses
the previously proved literal equality Q(zeta_2)=Q. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformSmallFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open SourceScalarCyclotomicExponentR6 OrdinarySelectedCyclotomicR6
open OrdinaryUniformSelectorCoordinatesR6 SourceUniformCyclotomicPacketR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

open StandardUnitaryDeterminantQuotientR3

/-- A positive cyclotomic index at most two generates the rational subfield. -/
theorem cyclotomic_small (r : ℕ) (hr : 0 < r) (hrsmall : r ≤ 2) :
    cyclotomicField r = ⊥ := by
  have hrdvd : r ∣ 2 := by
    have he : r = 1 ∨ r = 2 := by omega
    rcases he with rfl | rfl <;> simp
  apply le_antisymm _ bot_le
  simpa only [FiniteAdditiveCharacterFieldR2.cyclotomic_two] using
    (cyclotomicField_le_of_dvd hrdvd)

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (Matrix.SpecialLinearGroup.toGL) ∘ (linearUpper F k a).subtype) = 1)


variable (theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) theta (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))

include hsep hk hlam htotal hSL hAbove in
theorem linear_constituent_field_of_char_two (hp : p = 2) :
    theta.field = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) := by
  have hf := SourceUniformAllConstituentFieldsR6.linear_constituent_field_join
    h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam htotal theta hAbove
  simpa only [hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two, sup_bot_eq] using hf

include hsep hk hlam htotal hSL hAbove in
theorem linear_beta_field_of_small_conductor
    (hselect : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
      ((theta : _ → ℂ) ∘ (linearUpper F k a).subtype) = 1)
    (hrsmall : (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ≤ 2) :
    (linearBeta F k a p theta hselect).field = cyclotomicField p := by
  have hr : 0 < (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) :=
    PrimitivePowerValueFieldR3.quotient_gcd_pos
      (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  have hu := SourceUniformSelectedFieldsR6.linear_beta_field_le
    h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
    hSL t hlam theta hAbove
    (linear_realization_multiplicity F k a p theta hselect) htotal
  rw [cyclotomic_small _ hr hrsmall, bot_sup_eq] at hu
  exact le_antisymm hu
    (linear_beta_field_bounds F k a p theta hselect hk (by omega)).1
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (toGU F K hquad (rank k a)) ∘ (unitaryUpper F K hquad k a).subtype) = 1)


variable (theta : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) theta (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))

include hsep hk hlam htotal hSU hAbove in
theorem unitary_constituent_field_of_char_two (hp : p = 2) :
    theta.field = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) := by
  have hf := SourceUniformAllConstituentFieldsR6.unitary_constituent_field_join
    h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
      hSU t hlam htotal theta hAbove
  simpa only [hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two, sup_bot_eq] using hf

include hsep hk hlam htotal hSU hAbove in
theorem unitary_beta_field_of_small_conductor
    (hselect : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      ((theta : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1)
    (hrsmall : (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ 2) :
    (unitaryBeta F K hquad k a p theta hselect).field = cyclotomicField p := by
  have hr : 0 < (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) :=
    PrimitivePowerValueFieldR3.quotient_gcd_pos
      (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  have hu := SourceUniformSelectedFieldsR6.unitary_beta_field_le
    h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
    hSU t hlam theta hAbove
    (unitary_realization_multiplicity F K hquad k a p theta hselect) htotal
  rw [cyclotomic_small _ hr hrsmall, bot_sup_eq] at hu
  exact le_antisymm hu
    (unitary_beta_field_bounds F K hquad k a p theta hselect hk (by omega)).1
end Unitary

end Feit.SourceUniformSmallFieldsR6
