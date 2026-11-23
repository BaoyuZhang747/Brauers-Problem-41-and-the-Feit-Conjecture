import Feit.SourceUnequalLinearMultiplicityOneR6
import Feit.SourceLinearCaseConclusionsR6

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
namespace Feit.SourceUnequalLinearCenteredMatchedR6
open OrdinaryUnequalConstituentPairsR6 OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 OrdinaryUnequalSelectorCoordinatesR6
open SourceLinearMatchedCasesR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (psi lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b)))]

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p psi
  (linearScalarLabel F L p psi k h2kp lam a b ha hbpos hstable)
local notation "totalProof" => SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
  F L p psi k h2kp lam a b ha hbpos hab hstable
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype (linearUpper F k a b hab)) rho (linearEta F k a b hab p) totalProof
local notation "r" => Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs

include hsep hlam hSL hKL in
theorem unequal_small_centered_matched
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (linearUpper F k a b hab) (linearEta F k a b hab p)))
    (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (hrsmall : r ≤ 2) :
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k a b))
      (hselect : characterInnerProduct
        (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
        (chi.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype)=1),
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) ≤
        linearPairLower F k a b hab p g ∧
      linearPairLower F k a b hab p g < ⊤ ∧
      (∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
        linearPairBeta F k a b hab p g chi hselect (centerInclusion _ _ z) /
          linearPairBeta F k a b hab p g chi hselect 1 = chi z.val / chi 1) ∧
      ∃ P : CyclotomicMatchedPairRealization
          (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) chi.realization (automorphisms chi),
        ∃ E : linearPairLower F k a b hab p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
          (∀ m, P.pair.alpha.character (E m)=linearPairBeta F k a b hab p g chi hselect m) ∧
          P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
          P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by
  obtain ⟨g, _, hselect, hbeta, _, hproper, _, _, P, E, hcoord, htrace⟩ :=
    SourceLinearAllMatchedCasesR6.unequal_small_every_source_selector
      h hb hJordan hGL hsep F L p psi k h2kp lam a b ha hbpos hab hstable
      hSL t hlam totalProof hKL hOmega hLower chi hAbove hrsmall
  have hjoin := SourceUnequalAllConstituentFieldsR6.linear_constituent_field_join
    h hb hJordan hGL hsep F L p psi k h2kp lam a b ha hbpos hab hstable
    hSL t hlam totalProof chi hAbove
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F-1) (NeZero.pos k)) t.natAbs
  have hfield : (linearPairBeta F k a b hab p g chi hselect).field =
      cyclotomicField r ⊔ cyclotomicField p := by
    rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall,bot_sup_eq]
    exact hbeta
  have hpa := SourceConstituentConclusionAssemblyR6.alpha_field_of_beta chi
    (linearPairBeta F k a b hab p g chi hselect) P E htrace
  exact ⟨g,hselect,center_le_originalLower _ _,hproper,
    fun z => beta_normalized_center _ _ chi hselect z,
    P,E,hcoord,htrace,hpa.trans (hfield.trans hjoin.symm),hpa.trans hfield⟩

end Feit.SourceUnequalLinearCenteredMatchedR6
