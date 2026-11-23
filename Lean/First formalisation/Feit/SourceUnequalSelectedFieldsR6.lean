import Feit.OrdinarySelectedCyclotomicR6
import Feit.OrdinaryUnequalSelectorCoordinatesR6
import Feit.SourcePacketCyclotomicFieldsR6
import Feit.SourceSelectorSubspaceR2
import Feit.SourceUnequalConstituentFieldsR6

/-! Individual upper bounds and compositum equalities for the original
two-unequal-staircase canonical rho. The actual centered-string U1 and eta use
the source row lengths k*((a-i)+(b-i)), with a>b>=1 and k=1 retained.
The literal total eta/rho multiplicity-one hypothesis remains an OPEN source
obligation. No desired coefficient fixedness or field bound is assumed;
the original same-psi two-colour packet exponent theorem supplies the action.
This does not prove source total multiplicity, beta's lower cyclotomic value,
the pair-selection bijection or the full matched-pair conclusion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalSelectedFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open SourceScalarCyclotomicExponentR6 OrdinarySelectedCyclotomicR6
open OrdinaryUnequalSelectorCoordinatesR6 SourcePacketCyclotomicEquationR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
  (hselect : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    (chi.realization.representation.character ∘ (linearUpper F k a b hab).subtype) = 1)
  (htotal : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (Matrix.SpecialLinearGroup.toGL) ∘ (linearUpper F k a b hab).subtype) = 1)

include hsep hlam hAbove hselect htotal hSL in
theorem linear_chi_field_le :
    chi.field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  let r := Nat.gcd k (Nat.card F - 1) / Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs
  have hr : 0 < r := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have heta : Irr.LiesAbove (linearUpper F k a b hab).subtype (linearEta F k a b hab p) chi := by
    change characterInnerProduct _ ((chi : _ → ℂ) ∘ _) ≠ 0
    have hs : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
        ((chi : _ → ℂ) ∘ (linearUpper F k a b hab).subtype) = 1 := by
      have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
        chi.realization_character
      rw [hchi] at hselect
      exact hselect
    rw [hs]
    exact one_ne_zero
  have hetafield : (linearEta F k a b hab p).field ≤ cyclotomicField p := by
    rw [linear_eta_field F k a b hab p (NeZero.pos k) hb]
  obtain ⟨M, hM, hw⟩ := SourcePacketCyclotomicFieldsR6.psiValue_exists_order L p ψ lam
  apply selected_field_le_of_exponent_criterion
    (Matrix.SpecialLinearGroup.toGL) (linearUpper F k a b hab).subtype
    (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (linearEta F k a b hab p)
    htotal chi hAbove heta hSL (psiValue L p ψ lam) M hM hw r hr ?_
    (cyclotomicField r ⊔ cyclotomicField p)
    (sup_le (cyclotomicField_le_closure hr)
      (cyclotomicField_le_closure (Fact.out : p.Prime).pos))
    (hetafield.trans le_sup_right) le_sup_left
  intro σ u hu
  apply linear_packet_fixed_iff_reduced_dvd h hbasis hJordan hGL hsep F L p ψ
    k h2kp lam a b ha hb (by omega) hstable hSL σ u t _ hlam
  simpa only [IntermediateField.coe_pow, psiValue_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu

include hsep hlam hAbove htotal hSL in
theorem linear_beta_field_le :
    (SourceSelectorCoverR2.beta chi.realization.representation
      (linearUpper F k a b hab) (linearEta F k a b hab p) hselect).field ≤
      cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  have hbnd := (SourceSelectorCoverR2.beta_field_bounds chi.realization.representation
    (linearUpper F k a b hab) (linearEta F k a b hab p) hselect).2
  apply hbnd.trans
  apply sup_le
  · have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
      chi.realization_character
    rw [hchi]
    exact linear_chi_field_le h hbasis hJordan hGL hsep F L p ψ
      k h2kp lam a b ha hb hab hstable hSL t hlam chi hAbove hselect htotal
  · rw [linear_eta_field F k a b hab p (NeZero.pos k) hb]
    exact le_sup_right
include hsep hlam hAbove hselect htotal hSL in
theorem linear_chi_field_join :
    chi.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  apply le_antisymm
  · exact sup_le (linear_chi_field_le
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam chi hAbove hselect htotal) le_sup_right
  · exact sup_le
      ((SourceUnequalConstituentFieldsR6.linear_constituent_field_lower
        h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb (by omega) hstable
        hSL t hlam chi hAbove).trans le_sup_left) le_sup_right

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (chi : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
  (hselect : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    (chi.realization.representation.character ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (toGU F K hquad (rank k a b)) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

include hsep hlam hAbove hselect htotal hSU in
theorem unitary_chi_field_le :
    chi.field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  let r := Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs
  have hr : 0 < r := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have heta : Irr.LiesAbove (unitaryUpper F K hquad k a b hab).subtype (unitaryEta F K hquad k a b hab p) chi := by
    change characterInnerProduct _ ((chi : _ → ℂ) ∘ _) ≠ 0
    have hs : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
        ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1 := by
      have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
        chi.realization_character
      rw [hchi] at hselect
      exact hselect
    rw [hs]
    exact one_ne_zero
  have hetafield : (unitaryEta F K hquad k a b hab p).field ≤ cyclotomicField p := by
    rw [unitary_eta_field F K hquad k a b hab p (NeZero.pos k) hb]
  obtain ⟨M, hM, hw⟩ := SourcePacketCyclotomicFieldsR6.psiValue_exists_order L p ψ lam
  apply selected_field_le_of_exponent_criterion
    (toGU F K hquad (rank k a b)) (unitaryUpper F K hquad k a b hab).subtype
    (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (unitaryEta F K hquad k a b hab p)
    htotal chi hAbove heta hSU (psiValue L p ψ lam) M hM hw r hr ?_
    (cyclotomicField r ⊔ cyclotomicField p)
    (sup_le (cyclotomicField_le_closure hr)
      (cyclotomicField_le_closure (Fact.out : p.Prime).pos))
    (hetafield.trans le_sup_right) le_sup_left
  intro σ u hu
  apply unitary_packet_fixed_iff_reduced_dvd h hbasis hJordan hGU hsep F K L hquad e p ψ
    k h2kp lam a b ha hb (by omega) hstable σ u t _ hlam hSU
  simpa only [IntermediateField.coe_pow, psiValue_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu

include hsep hlam hAbove htotal hSU in
theorem unitary_beta_field_le :
    (SourceSelectorCoverR2.beta chi.realization.representation
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p) hselect).field ≤
      cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  have hbnd := (SourceSelectorCoverR2.beta_field_bounds chi.realization.representation
    (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p) hselect).2
  apply hbnd.trans
  apply sup_le
  · have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
      chi.realization_character
    rw [hchi]
    exact unitary_chi_field_le h hbasis hJordan hGU hsep F K L hquad e p ψ
      k h2kp lam a b ha hb hab hstable hSU t hlam chi hAbove hselect htotal
  · rw [unitary_eta_field F K hquad k a b hab p (NeZero.pos k) hb]
    exact le_sup_right
include hsep hlam hAbove hselect htotal hSU in
theorem unitary_chi_field_join :
    chi.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  apply le_antisymm
  · exact sup_le (unitary_chi_field_le
      h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      hSU t hlam chi hAbove hselect htotal) le_sup_right
  · exact sup_le
      ((SourceUnequalConstituentFieldsR6.unitary_constituent_field_lower
        h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb (by omega) hstable
        t hlam hSU chi hAbove).trans le_sup_left) le_sup_right

end Unitary

end Feit.SourceUnequalSelectedFieldsR6
