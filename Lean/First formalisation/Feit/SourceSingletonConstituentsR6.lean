import Feit.SourceSingletonUnipotentR6
import Feit.GreenFormulaRestrictionsR3
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! The literal k=1 canonical source character has exactly the original
unipotent staircase restriction as its constituent. This closes the
constituent identification in typea_assembly.tex33--37; it does not supply
the geometric rho interface or a matched-pair construction. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceSingletonConstituentsR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformRootCosetR6 FiniteMatrixPrimaryOrbitsR3
open SourceSingletonIdentityLabelR6 FiniteUnitaryEigenKernelProfilesR3
open FullGreenFormulaCharactersR4 GreenFormulaRestrictionsR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (lam : Lˣ) (a : ℕ) (ha : 0<a)
  (hstable : Stable (scalarFrobenius F L) 1 lam)

local notation "rho" => linearCharacter h hb hJordan hGL F L (rank 1 a) (rank_pos ha)
  (linearDualLabel F L p psi 1 (by simp) lam a ha hstable)
local notation "u" => linearRestriction h hb hJordan hUnip hres F L (rank 1 a)
  (rank_pos ha) (staircasePartition a)

theorem linear_constituent (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank 1 a)) F))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho) : chi=u := by
  have heq : (rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL = (u : _ → ℂ) := by
    funext g
    exact (SourceSingletonUnipotentR6.linear_restriction h hb hJordan hGL hUnip
      F L p psi lam a ha hstable g).trans
      (linearRestriction_apply h hb hJordan hUnip hres F L (rank 1 a)
        (rank_pos ha) (staircasePartition a) g).symm
  change characterInnerProduct (chi : _ → ℂ) ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) ≠ 0 at hchi
  rw [heq,OrdinaryFiniteCharacterExpansionR6.irreducible_pairing] at hchi
  by_cases he : u=chi
  · exact he.symm
  · simp only [if_neg he,ne_eq,not_true_eq_false] at hchi

include hUnip hres in
theorem linear_constituent_field (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank 1 a)) F))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho) : chi.field=⊥ := by
  rw [linear_constituent h hb hJordan hGL hUnip hres F L p psi lam a ha hstable chi hchi]
  exact linearRestriction_field h hb hJordan hUnip hres F L (rank 1 a)
    (rank_pos ha) (staircasePartition a)
end Linear

section Unitary
variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (lam : Lˣ) (a : ℕ) (ha : 0<a)
  (hstable : Stable (inverseFrobenius F L) 1 lam)

local instance finiteSpecial (n : ℕ) : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "rho" => unitaryCharacter h hb hJordan hGU F K L hquad e (rank 1 a) (rank_pos ha)
  (unitaryDualLabel F L p psi 1 (by simp) lam a ha hstable)
local notation "u" => unitaryRestriction h hb hJordan hUnip hres F K L hquad e (rank 1 a)
  (rank_pos ha) (staircasePartition a)

theorem unitary_constituent (chi : Irr (standardSU F K hquad (rank 1 a)))
    (hchi : Irr.LiesAbove (toGU F K hquad (rank 1 a)) chi rho) : chi=u := by
  have heq : (rho : _ → ℂ) ∘ (toGU F K hquad (rank 1 a)) = (u : _ → ℂ) := by
    funext g
    exact (SourceSingletonUnipotentR6.unitary_restriction h hb hJordan hGU hUnip
      F K L hquad e p psi lam a ha hstable g).trans
      (unitaryRestriction_apply h hb hJordan hUnip hres F K L hquad e (rank 1 a)
        (rank_pos ha) (staircasePartition a) g).symm
  change characterInnerProduct (chi : _ → ℂ) ((rho : _ → ℂ) ∘ (toGU F K hquad (rank 1 a))) ≠ 0 at hchi
  rw [heq,OrdinaryFiniteCharacterExpansionR6.irreducible_pairing] at hchi
  by_cases he : u=chi
  · exact he.symm
  · simp only [if_neg he,ne_eq,not_true_eq_false] at hchi

include hUnip hres in
theorem unitary_constituent_field (chi : Irr (standardSU F K hquad (rank 1 a)))
    (hchi : Irr.LiesAbove (toGU F K hquad (rank 1 a)) chi rho) : chi.field=⊥ := by
  rw [unitary_constituent h hb hJordan hGU hUnip hres F K L hquad e p psi lam a ha hstable chi hchi]
  exact unitaryRestriction_field h hb hJordan hUnip hres F K L hquad e (rank 1 a)
    (rank_pos ha) (staircasePartition a)
end Unitary
end Feit.SourceSingletonConstituentsR6
