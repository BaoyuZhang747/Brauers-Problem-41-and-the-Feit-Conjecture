import Feit.SourceUnitaryCanonicalSupplementR6
import Feit.SourceUniformCanonicalBetaFieldsR6
import Feit.SourceUniformSmallFieldsR6
import Feit.SourceUnequalSelectedFieldsR6
import Feit.SourceSelectorMatchedPairR2

/-! Actual matched-pair realizations for the fixed selected original SU
character in the source cases uniform a=1 and uniform/unequal r<=2.
The same U1/eta, actual normalizer M and selected beta are retained.
The field inclusion needed by the selector is DERIVED from the proved
source fields, never supplied. The full character automorphism supplement
is the proved canonical coordinate theorem. Only original total eta
multiplicity1/selected1 and the old precise KL and Brauer inputs remain.
No all-constituent or general-conductor matched-pair claim is made here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnitaryMatchedCasesR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 FiniteUnitaryEigenKernelProfilesR3
open OrdinaryUniformRootCosetR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2

section CoverNames
variable {N : Type} [Group N] [Finite N] [Group.IsPerfect N] (chi : Irr N)
local instance : Nonempty (Fin chi.realization.dimension) := ⟨⟨0, chi.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible

abbrev cover := SourceSelectorCoverR2.Cover chi chi.realization.representation
  (fun n => congrFun chi.realization_character n)

abbrev coverLower (U : Subgroup N) (eta : Irr U) :=
  SourceSelectorCoverR2.lower chi chi.realization.representation
    (fun n => congrFun chi.realization_character n) U eta
end CoverNames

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
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (theta : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) theta (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hselect : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((theta : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ toGU F K hquad (rank k a) ∘ (unitaryUpper F K hquad k a).subtype) = 1)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a))]
  (hn : 3 ≤ rank k a)

local instance : Nonempty (Fin theta.realization.dimension) := ⟨⟨0, theta.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible

variable (hOmega : BrauerRealisationInput (cover theta))
  (hLower : BrauerRealisationInput (coverLower theta (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))

include hsep hk hlam hAbove htotal hSU hKL hn hOmega hLower in
theorem uniform_small_source_selector
    (hrsmall : (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ 2) :
    unitaryLower F K hquad k a p < ⊤ ∧
      Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
        theta.realization.representation (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)) ∧
      ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad (rank k a))
          theta.realization (automorphisms theta),
        ∃ E : unitaryLower F K hquad k a p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (E m) = unitaryBeta F K hquad k a p theta hselect m) := by
  have hupper := SourceUniformSelectedFieldsR6.unitary_chi_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
    hSU t hlam theta hAbove (unitary_realization_multiplicity F K hquad k a p theta hselect) htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq] at hupper
  have hfield : theta.field ≤ (unitaryBeta F K hquad k a p theta hselect).field := hupper.trans
    (unitary_beta_field_bounds F K hquad k a p theta hselect hk (by omega)).1
  have hproduct := SourceUnitaryCanonicalSupplementR6.uniform_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable hsep theta hKL hn htotal hAbove hselect
  have hproper := (unitary_geometry F K hquad k a p hk (by omega)).2
  refine ⟨hproper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)
    (unitary_realization_multiplicity F K hquad k a p theta hselect) hproduct hproper hfield hOmega hLower

include hsep hk hlam hAbove htotal hSU hKL hn hOmega hLower in
theorem uniform_one_source_selector (haone : a = 1) :
    unitaryLower F K hquad k a p < ⊤ ∧
      Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
        theta.realization.representation (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)) ∧
      ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad (rank k a))
          theta.realization (automorphisms theta),
        ∃ E : unitaryLower F K hquad k a p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (E m) = unitaryBeta F K hquad k a p theta hselect m) := by
  subst a
  have hupper := SourceUniformSelectedFieldsR6.unitary_chi_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp hk lam 1 ha hstable
    hSU t hlam theta hAbove (unitary_realization_multiplicity F K hquad k 1 p theta hselect) htotal
  have hbeta := SourceUniformCanonicalBetaFieldsR6.unitary_beta_field_eq
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp lam hstable t hlam
    theta hAbove hselect hk hSU htotal
  have hfield : theta.field ≤ (unitaryBeta F K hquad k 1 p theta hselect).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.uniform_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k hkp lam 1 ha hstable hsep theta hKL hn htotal hAbove hselect
  have hproper := (unitary_geometry F K hquad k 1 p hk (by omega)).2
  refine ⟨hproper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) (unitaryUpper F K hquad k 1) (unitaryEta F K hquad k 1 p)
    (unitary_realization_multiplicity F K hquad k 1 p theta hselect) hproduct hproper hfield hOmega hLower

end Uniform

section Unequal
open OrdinaryUnequalSelectorCoordinatesR6
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)  (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (theta : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
  (hselect : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((theta : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a b))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b))]
  (hn : 3 ≤ rank k a b)

local instance : Nonempty (Fin theta.realization.dimension) := ⟨⟨0, theta.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible

variable (hOmega : BrauerRealisationInput (cover theta))
  (hLower : BrauerRealisationInput (coverLower theta (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))

include hsep hlam hAbove htotal hSU hKL hn hOmega hLower in
theorem unequal_small_source_selector
    (hrsmall : (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ 2) :
    unitaryLower F K hquad k a b hab p < ⊤ ∧
      Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
        theta.realization.representation (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)) ∧
      ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad (rank k a b))
          theta.realization (automorphisms theta),
        ∃ E : unitaryLower F K hquad k a b hab p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (E m) = unitaryBeta F K hquad k a b hab p theta hselect m) := by
  have hupper := SourceUnequalSelectedFieldsR6.unitary_chi_field_le
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
    hSU t hlam theta hAbove (unitary_realization_multiplicity F K hquad k a b hab p theta hselect) htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq] at hupper
  have hfield : theta.field ≤ (unitaryBeta F K hquad k a b hab p theta hselect).field := hupper.trans
    (unitary_beta_field_bounds F K hquad k a b hab p theta hselect (NeZero.pos k) hb).1
  have hproduct := SourceUnitaryCanonicalSupplementR6.unequal_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable hsep theta hKL hn htotal hAbove hselect
  have hproper := (unitary_geometry F K hquad k a b hab p (NeZero.pos k) hb).2
  refine ⟨hproper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)
    (unitary_realization_multiplicity F K hquad k a b hab p theta hselect) hproduct hproper hfield hOmega hLower

end Unequal

end Feit.SourceUnitaryMatchedCasesR6
