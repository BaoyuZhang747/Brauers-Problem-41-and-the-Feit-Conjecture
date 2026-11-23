import Feit.OrdinaryLinearSupplementCoordinatesR6
import Feit.SourceUniformCanonicalBetaFieldsR6
import Feit.SourceUniformSmallFieldsR6
import Feit.SourceUnequalSelectedFieldsR6
import Feit.SourceSelectorMatchedPairR2

/-! Actual matched-pair realizations for the fixed selected original SL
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
namespace Feit.SourceLinearMatchedCasesR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 FiniteMatrixPrimaryOrbitsR3
open OrdinaryUniformRootCosetR6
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
  (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

section Uniform
open OrdinaryUniformSelectorCoordinatesR6
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) theta (linearRho h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hselect : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((theta : _ → ℂ) ∘ (linearUpper F k a).subtype) = 1)
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) = 1)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a)))]
  (hn : 3 ≤ rank k a)

local instance : Nonempty (Fin theta.realization.dimension) := ⟨⟨0, theta.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible

variable (hOmega : BrauerRealisationInput (cover theta))
  (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a) (linearEta F k a p)))

include hsep hk hlam hAbove htotal hSL hKL hn hOmega hLower in
theorem uniform_small_source_selector
    (hrsmall : (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ≤ 2) :
    linearLower F k a p < ⊤ ∧
      Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
        theta.realization.representation (linearUpper F k a) (linearEta F k a p)) ∧
      ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin (rank k a)) F)
          theta.realization (automorphisms theta),
        ∃ E : linearLower F k a p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (E m) = linearBeta F k a p theta hselect m) := by
  have hupper := SourceUniformSelectedFieldsR6.linear_chi_field_le
    h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
    hSL t hlam theta hAbove (linear_realization_multiplicity F k a p theta hselect) htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq] at hupper
  have hfield : theta.field ≤ (linearBeta F k a p theta hselect).field := hupper.trans
    (linear_beta_field_bounds F k a p theta hselect hk (by omega)).1
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.uniform_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p ψ k hkp lam a ha hstable hn theta htotal hAbove hselect
  have hproper := (linear_geometry F k a p hk (by omega)).2
  refine ⟨hproper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) (linearUpper F k a) (linearEta F k a p)
    (linear_realization_multiplicity F k a p theta hselect) hproduct hproper hfield hOmega hLower

include hsep hk hlam hAbove htotal hSL hKL hn hOmega hLower in
theorem uniform_one_source_selector (haone : a = 1) :
    linearLower F k a p < ⊤ ∧
      Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
        theta.realization.representation (linearUpper F k a) (linearEta F k a p)) ∧
      ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin (rank k a)) F)
          theta.realization (automorphisms theta),
        ∃ E : linearLower F k a p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (E m) = linearBeta F k a p theta hselect m) := by
  subst a
  have hupper := SourceUniformSelectedFieldsR6.linear_chi_field_le
    h hbasis hJordan hGL hsep F L p ψ k hkp hk lam 1 ha hstable
    hSL t hlam theta hAbove (linear_realization_multiplicity F k 1 p theta hselect) htotal
  have hbeta := SourceUniformCanonicalBetaFieldsR6.linear_beta_field_eq
    h hbasis hJordan hGL hsep F L p ψ k hkp lam hstable t hlam
    theta hAbove hselect hk hSL htotal
  have hfield : theta.field ≤ (linearBeta F k 1 p theta hselect).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.uniform_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p ψ k hkp lam 1 ha hstable hn theta htotal hAbove hselect
  have hproper := (linear_geometry F k 1 p hk (by omega)).2
  refine ⟨hproper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) (linearUpper F k 1) (linearEta F k 1 p)
    (linear_realization_multiplicity F k 1 p theta hselect) hproduct hproper hfield hOmega hLower

end Uniform

section Unequal
open OrdinaryUnequalSelectorCoordinatesR6
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)  (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) theta (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
  (hselect : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((theta : _ → ℂ) ∘ (linearUpper F k a b hab).subtype) = 1)
  (htotal : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) = 1)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b)))]

local instance : Nonempty (Fin theta.realization.dimension) := ⟨⟨0, theta.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible

variable (hOmega : BrauerRealisationInput (cover theta))
  (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a b hab) (linearEta F k a b hab p)))

include hsep hlam hAbove htotal hSL hKL hOmega hLower in
theorem unequal_small_source_selector
    (hrsmall : (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ≤ 2) :
    linearLower F k a b hab p < ⊤ ∧
      Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
        theta.realization.representation (linearUpper F k a b hab) (linearEta F k a b hab p)) ∧
      ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin (rank k a b)) F)
          theta.realization (automorphisms theta),
        ∃ E : linearLower F k a b hab p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (E m) = linearBeta F k a b hab p theta hselect m) := by
  have hupper := SourceUnequalSelectedFieldsR6.linear_chi_field_le
    h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
    hSL t hlam theta hAbove (linear_realization_multiplicity F k a b hab p theta hselect) htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq] at hupper
  have hfield : theta.field ≤ (linearBeta F k a b hab p theta hselect).field := hupper.trans
    (linear_beta_field_bounds F k a b hab p theta hselect (NeZero.pos k) hb).1
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.unequal_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p ψ k h2kp lam a b ha hb hab hstable theta htotal hAbove hselect
  have hproper := (linear_geometry F k a b hab p (NeZero.pos k) hb).2
  refine ⟨hproper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) (linearUpper F k a b hab) (linearEta F k a b hab p)
    (linear_realization_multiplicity F k a b hab p theta hselect) hproduct hproper hfield hOmega hLower

end Unequal

end Feit.SourceLinearMatchedCasesR6
