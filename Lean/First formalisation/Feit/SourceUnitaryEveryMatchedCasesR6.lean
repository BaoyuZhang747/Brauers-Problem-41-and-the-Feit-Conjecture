import Feit.SourceUnitaryMatchedCasesR6
import Feit.OrdinarySelectedCharacterR6
import Feit.OrdinarySelectorMatchedTransportR6
import Feit.SourceConstituentConclusionAssemblyR6
import Feit.SourceUnequalAllConstituentFieldsR6

/-! The actual manuscript matched-pair and field conclusion for EVERY original
SU constituent, in the uniform a=1 and uniform/unequal reduced-conductor<=2
cases. One actual source constituent is chosen from original total eta
multiplicity one. Its exact source cover Brauer models are fixed before the
arbitrary constituent; the whole matched cover is transported along the same
actual GU conjugator as U, eta and beta. No chosen constituent, selected-one,
field inclusion, beta-field equality or automorphism supplement is supplied
to the three final source-case theorems. Total eta multiplicity one remains
an explicit OPEN manuscript obligation, alongside the old stated inputs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnitaryEveryMatchedCasesR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 FiniteUnitaryEigenKernelProfilesR3
open OrdinaryUniformRootCosetR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 SourceUnitaryMatchedCasesR6
open StandardUnitaryDeterminantQuotientR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

local instance (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

section Uniform
open OrdinaryUniformSelectorCoordinatesR6
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) 
  (hstable : Stable (inverseFrobenius F L) k lam)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ toGU F K hquad (rank k a) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

/-- The source character is actually selected from total multiplicity one. -/
abbrev uniformSelected : Irr (standardSU F K hquad (rank k a)) :=
  OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a))
    (unitaryUpper F K hquad k a).subtype (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable))
    (unitaryEta F K hquad k a p) htotal

local notation "theta0" => uniformSelected h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable htotal

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a))]
  (hn : 3 ≤ rank k a)

include htotal hsep hk hlam hSU hKL hn in
theorem uniform_small_constituent_conclusion
  (hOmega : BrauerRealisationInput (cover theta0))
  (hLower : BrauerRealisationInput (coverLower theta0
    (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))
  (chi : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
    (hrsmall : (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ 2) :
    SourceUniformConclusionR6.ConstituentConclusion chi (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) p := by
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k a)) (unitaryUpper F K hquad k a).subtype
    (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) (unitaryEta F K hquad k a p) htotal
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a)) theta0 (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hs : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      ((theta0 : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1 := hp.2
  have hreal := unitary_realization_multiplicity F K hquad k a p theta0 hs
  have hupper := SourceUniformSelectedFieldsR6.unitary_chi_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable hSU t hlam theta0 h0 hreal htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  have hbetaUpper := SourceUniformSelectedFieldsR6.unitary_beta_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable hSU t hlam theta0 h0 hreal htotal
  have hbeta : (unitaryBeta F K hquad k a p theta0 hs).field =
      cyclotomicField (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
    apply le_antisymm hbetaUpper
    rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq]
    exact (unitary_beta_field_bounds F K hquad k a p theta0 hs hk (by omega)).1
  have hfield : (theta0).field ≤ (unitaryBeta F K hquad k a p theta0 hs).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.uniform_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable hsep theta0 hKL hn htotal h0 hs
  have hproper := (unitary_geometry F K hquad k a p hk (by omega)).2
  obtain ⟨g, _, ht, hbt, _, _, _, _, P, E, _, htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (determinantHom F K hquad (rank k a)) (toGU F K hquad (rank k a))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a))
      (determinantHom_ker F K hquad (rank k a))
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p) (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable))
      theta0 chi h0 hAbove hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUniformAllConstituentFieldsR6.unitary_constituent_field_join
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable hSU t hlam htotal chi hAbove
  exact SourceConstituentConclusionAssemblyR6.of_beta chi (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) p _ P E htrace
    (hbt.symm.trans hbeta) hjoin

include htotal hsep hk hlam hSU hKL hn in
theorem uniform_one_constituent_conclusion
  (hOmega : BrauerRealisationInput (cover theta0))
  (hLower : BrauerRealisationInput (coverLower theta0
    (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))
  (chi : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
    (haone : a = 1) :
    SourceUniformConclusionR6.ConstituentConclusion chi (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) p := by
  subst a
  let thetaOne := uniformSelected h hbasis hJordan hGU F K L hquad e p ψ k hkp lam 1 ha hstable htotal
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k 1)) (unitaryUpper F K hquad k 1).subtype
    (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k 1) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 ha hstable)) (unitaryEta F K hquad k 1 p) htotal
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k 1)) thetaOne (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k 1) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 ha hstable)) := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hs : characterInnerProduct (unitaryEta F K hquad k 1 p : unitaryUpper F K hquad k 1 → ℂ)
      ((thetaOne : _ → ℂ) ∘ (unitaryUpper F K hquad k 1).subtype) = 1 := hp.2
  have hreal := unitary_realization_multiplicity F K hquad k 1 p thetaOne hs
  have hupper := SourceUniformSelectedFieldsR6.unitary_chi_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam 1 ha hstable hSU t hlam thetaOne h0 hreal htotal
  have hbeta := SourceUniformCanonicalBetaFieldsR6.unitary_beta_field_eq
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp lam hstable t hlam
    thetaOne h0 hs hk hSU htotal
  have hfield : thetaOne.field ≤ (unitaryBeta F K hquad k 1 p thetaOne hs).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.uniform_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k hkp lam 1 ha hstable hsep thetaOne hKL hn htotal h0 hs
  have hproper := (unitary_geometry F K hquad k 1 p hk (by omega)).2
  obtain ⟨g, _, ht, hbt, _, _, _, _, P, E, _, htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (determinantHom F K hquad (rank k 1)) (toGU F K hquad (rank k 1))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k 1))
      (determinantHom_ker F K hquad (rank k 1))
      (unitaryUpper F K hquad k 1) (unitaryEta F K hquad k 1 p) (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k 1) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 ha hstable))
      thetaOne chi h0 hAbove hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUniformAllConstituentFieldsR6.unitary_constituent_field_join
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam 1 ha hstable hSU t hlam htotal chi hAbove
  exact SourceConstituentConclusionAssemblyR6.of_beta chi (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) p _ P E htrace
    (hbt.symm.trans hbeta) hjoin

end Uniform

section Unequal
open OrdinaryUnequalSelectorCoordinatesR6
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)  (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

/-- The source character is actually selected from total multiplicity one. -/
abbrev unequalSelected : Irr (standardSU F K hquad (rank k a b)) :=
  OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a b))
    (unitaryUpper F K hquad k a b hab).subtype (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable))
    (unitaryEta F K hquad k a b hab p) htotal

local notation "theta0" => unequalSelected h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable htotal

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a b))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b))]
  (hn : 3 ≤ rank k a b)

include htotal hab hsep hlam hSU hKL hn in
theorem unequal_small_constituent_conclusion
  (hOmega : BrauerRealisationInput (cover theta0))
  (hLower : BrauerRealisationInput (coverLower theta0
    (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
  (chi : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
    (hrsmall : (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ 2) :
    SourceUniformConclusionR6.ConstituentConclusion chi (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) p := by
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k a b)) (unitaryUpper F K hquad k a b hab).subtype
    (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (unitaryEta F K hquad k a b hab p) htotal
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta0 (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hs : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      ((theta0 : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1 := hp.2
  have hreal := unitary_realization_multiplicity F K hquad k a b hab p theta0 hs
  have hupper := SourceUnequalSelectedFieldsR6.unitary_chi_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable hSU t hlam theta0 h0 hreal htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  have hbetaUpper := SourceUnequalSelectedFieldsR6.unitary_beta_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable hSU t hlam theta0 h0 hreal htotal
  have hbeta : (unitaryBeta F K hquad k a b hab p theta0 hs).field =
      cyclotomicField (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
    apply le_antisymm hbetaUpper
    rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq]
    exact (unitary_beta_field_bounds F K hquad k a b hab p theta0 hs (NeZero.pos k) hb).1
  have hfield : (theta0).field ≤ (unitaryBeta F K hquad k a b hab p theta0 hs).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.unequal_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable hsep theta0 hKL hn htotal h0 hs
  have hproper := (unitary_geometry F K hquad k a b hab p (NeZero.pos k) hb).2
  obtain ⟨g, _, ht, hbt, _, _, _, _, P, E, _, htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (determinantHom F K hquad (rank k a b)) (toGU F K hquad (rank k a b))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
      (determinantHom_ker F K hquad (rank k a b))
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p) (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable))
      theta0 chi h0 hAbove hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUnequalAllConstituentFieldsR6.unitary_constituent_field_join
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable hSU t hlam htotal chi hAbove
  exact SourceConstituentConclusionAssemblyR6.of_beta chi (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) p _ P E htrace
    (hbt.symm.trans hbeta) hjoin

end Unequal

end Feit.SourceUnitaryEveryMatchedCasesR6
