import Feit.SourceUnequalUnitaryMultiplicityR6
import Feit.SourceUnitaryEveryMatchedCasesR6
import Feit.OrdinaryUnequalConstituentPairsR6

/-! The actual unequal matched realization and its SAME original lower
subgroup satisfy the additional whole-center and normalized-character
clause. The original constituent, conjugator, beta trace and lower
equivalence are retained together with both field equalities. Original
total eta multiplicity one is proved internally. The current matched-field
endpoint retains the reduced-conductor-at-most-two restriction. No center
inclusion, desired trace equality or unrelated subgroup is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalUnitaryCenteredMatchedR6
open OrdinaryUnequalConstituentPairsR6 OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
open FiniteUnitaryEigenKernelProfilesR3 OrdinaryUnequalSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryMatchedCasesR6 StandardUnitaryDeterminantQuotientR3

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (psi lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a b))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b))]
  (hn : 3 ≤ rank k a b)

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
  (unitaryScalarLabel F L p psi k h2kp lam a b ha hbpos hstable)
local notation "totalProof" => SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGUunip hKostka
  F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hGU
local notation "theta0" => SourceUnitaryEveryMatchedCasesR6.unequalSelected
  h hb hJordan hGU F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable totalProof
local notation "r" => Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs

include hsep hlam hSU hKL hn in
theorem unequal_small_centered_matched
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
    (chi : Irr (standardSU F K hquad (rank k a b)))
    (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi rho)
    (hrsmall : r ≤ 2) :
    ∃ (g : standardGU F K hquad (rank k a b))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
        (chi.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype)=1),
      Subgroup.center (standardSU F K hquad (rank k a b)) ≤
        unitaryPairLower F K hquad k a b hab p g ∧
      unitaryPairLower F K hquad k a b hab p g < ⊤ ∧
      (∀ z : Subgroup.center (standardSU F K hquad (rank k a b)),
        unitaryPairBeta F K hquad k a b hab p g chi hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k a b hab p g chi hselect 1 = chi z.val / chi 1) ∧
      ∃ P : CyclotomicMatchedPairRealization
          (standardSU F K hquad (rank k a b)) chi.realization (automorphisms chi),
        ∃ E : unitaryPairLower F K hquad k a b hab p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
          (∀ m, P.pair.alpha.character (E m)=unitaryPairBeta F K hquad k a b hab p g chi hselect m) ∧
          P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
          P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by

  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k a b)) (unitaryUpper F K hquad k a b hab).subtype
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
      (unitaryScalarLabel F L p psi k h2kp lam a b ha hbpos hstable)) (unitaryEta F K hquad k a b hab p) totalProof
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta0 (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
      (unitaryScalarLabel F L p psi k h2kp lam a b ha hbpos hstable)) := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hSelected : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      ((theta0 : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1 := hp.2
  have hreal := unitary_realization_multiplicity F K hquad k a b hab p theta0 hSelected
  have hupper := SourceUnequalSelectedFieldsR6.unitary_chi_field_le
    h hb hJordan hGU hsep F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hSU t hlam theta0 h0 hreal totalProof
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  have hbetaUpper := SourceUnequalSelectedFieldsR6.unitary_beta_field_le
    h hb hJordan hGU hsep F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hSU t hlam theta0 h0 hreal totalProof
  have hbeta : (unitaryBeta F K hquad k a b hab p theta0 hSelected).field =
      cyclotomicField (Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
    apply le_antisymm hbetaUpper
    rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq]
    exact (unitary_beta_field_bounds F K hquad k a b hab p theta0 hSelected (NeZero.pos k) hbpos).1
  have hfield : (theta0).field ≤ (unitaryBeta F K hquad k a b hab p theta0 hSelected).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.unequal_innerProduct
    h hb hJordan hGU F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hsep theta0 hKL hn totalProof h0 hSelected
  have hproper := (unitary_geometry F K hquad k a b hab p (NeZero.pos k) hbpos).2
  obtain ⟨g, _, hselect, hbt, _, hproperG, _, _, P, E, hcoord, htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (determinantHom F K hquad (rank k a b)) (toGU F K hquad (rank k a b))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
      (determinantHom_ker F K hquad (rank k a b))
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p) (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
      (unitaryScalarLabel F L p psi k h2kp lam a b ha hbpos hstable))
      theta0 chi h0 hAbove hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUnequalAllConstituentFieldsR6.unitary_constituent_field_join
    h hb hJordan hGU hsep F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hSU t hlam totalProof chi hAbove
  have hpa := SourceConstituentConclusionAssemblyR6.alpha_field_of_beta chi
    (unitaryPairBeta F K hquad k a b hab p g chi hselect) P E htrace
  have hfieldG := hbt.symm.trans hbeta
  exact ⟨g,hselect,center_le_originalLower _ _,hproperG,
    fun z => beta_normalized_center _ _ chi hselect z,
    P,E,hcoord,htrace,hpa.trans (hfieldG.trans hjoin.symm),hpa.trans hfieldG⟩

end Feit.SourceUnequalUnitaryCenteredMatchedR6
