import Feit.SourceLinearMatchedCasesR6
import Feit.OrdinarySelectedCharacterR6
import Feit.OrdinarySelectorMatchedTransportR6
import Feit.OrdinaryUniformConstituentPairsR6
import Feit.OrdinaryUnequalConstituentPairsR6

/-! Actual matched-pair realizations for EVERY original canonical SL
restriction constituent in the uniform a=1 and uniform/unequal r<=2 cases.
The source character is chosen from the literal OPEN total eta multiplicity
one, with both selection pairings proved. Its exact two Brauer cover inputs
are used once and transported by the same actual Clifford conjugator.
The lower subgroup is the actual conjugated pair stabilizer, its character
is the literal beta selected inside the original arbitrary constituent,
and its field is the stated cyclotomic field. No selected-character,
selected1, field inclusion, supplement, count or factorization premise
is supplied for the arbitrary constituent. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceLinearAllMatchedCasesR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 FiniteMatrixPrimaryOrbitsR3 OrdinaryUniformRootCosetR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2
open SourceLinearMatchedCasesR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)


section Uniform
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformConstituentPairsR6
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p)
  (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) = 1)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a)))]
  (hn : 3 ≤ rank k a)

local notation "rho" => linearRho h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)
local notation "SL" => Matrix.SpecialLinearGroup (Fin (rank k a)) F
local notation "U" => linearUpper F k a
local notation "eta0" => linearEta F k a p
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype U) rho eta0 htotal
local notation "r" => Nat.gcd k (Nat.card F - 1) / Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs

local instance (chi : Irr SL) : Nonempty (Fin chi.realization.dimension) :=
  ⟨⟨0, chi.realization.degree_pos⟩⟩
local instance (chi : Irr SL) : Representation.IsIrreducible chi.realization.representation :=
  chi.realization.irreducible

include hsep hlam hSL hKL htotal hk hn in
theorem uniform_small_every_source_selector
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 U eta0))
    (chi : Irr SL) (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (hrsmall : r ≤ 2) :
    ∃ g : StandardLinearInductionR3.generalLinear F (rank k a),
      (linearPairEta F k a p g).field = cyclotomicField p ∧
      ∃ ht : characterInnerProduct (linearPairEta F k a p g : linearPairUpper F k a g → ℂ)
          (chi.realization.representation.character ∘ (linearPairUpper F k a g).subtype) = 1,
        (linearPairBeta F k a p g chi ht).field = cyclotomicField p ∧
        chi.field ≤ (linearPairBeta F k a p g chi ht).field ∧
        linearPairLower F k a p g < ⊤ ∧
        InnerProduct (automorphisms chi)
          (lowerAutomorphisms chi (linearPairUpper F k a g) (linearPairEta F k a p g)) ∧
        Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
          chi.realization.representation (linearPairUpper F k a g) (linearPairEta F k a p g)) ∧
        ∃ P : CyclotomicMatchedPairRealization SL chi.realization (automorphisms chi),
          ∃ E : linearPairLower F k a p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
            (∀ m, P.pair.alpha.character (E m) = linearPairBeta F k a p g chi ht m) := by
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    Matrix.SpecialLinearGroup.toGL (U).subtype rho eta0 htotal
  have hi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta0 rho := hp.1.trans_ne one_ne_zero
  have hs := linear_realization_multiplicity F k a p theta0 hp.2
  have hupper := SourceUniformSelectedFieldsR6.linear_chi_field_le
    h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
    hSL t hlam theta0 hi hs htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq] at hupper
  have hbds := linear_beta_field_bounds F k a p theta0 hp.2 hk (by omega)
  have hbeta : (linearBeta F k a p theta0 hp.2).field = cyclotomicField p :=
    le_antisymm (hbds.2.trans (sup_le hupper le_rfl)) hbds.1
  have hfield : (theta0).field ≤ (linearBeta F k a p theta0 hp.2).field := hupper.trans hbds.1
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.uniform_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p ψ k hkp lam a ha hstable hn 
    theta0 htotal hi hp.2
  have hproper := (linear_geometry F k a p hk (by omega)).2
  obtain ⟨g, he, ht, hbf, hcf, hm, hprod, hirr, P, E, hE, hv⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a)))
      U eta0 rho theta0 chi hi hAbove hs hproduct hproper hfield hOmega hLower
  exact ⟨g, he.trans (linear_eta_field F k a p hk (by omega)), ht,
    hbf.symm.trans hbeta, hcf, hm, hprod, hirr, P, E, hE, hv⟩

include hsep hlam hSL hKL htotal hk hn in
theorem uniform_one_every_source_selector
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 U eta0))
    (chi : Irr SL) (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (haone : a = 1) :
    ∃ g : StandardLinearInductionR3.generalLinear F (rank k a),
      (linearPairEta F k a p g).field = cyclotomicField p ∧
      ∃ ht : characterInnerProduct (linearPairEta F k a p g : linearPairUpper F k a g → ℂ)
          (chi.realization.representation.character ∘ (linearPairUpper F k a g).subtype) = 1,
        (linearPairBeta F k a p g chi ht).field = cyclotomicField r ⊔ cyclotomicField p ∧
        chi.field ≤ (linearPairBeta F k a p g chi ht).field ∧
        linearPairLower F k a p g < ⊤ ∧
        InnerProduct (automorphisms chi)
          (lowerAutomorphisms chi (linearPairUpper F k a g) (linearPairEta F k a p g)) ∧
        Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
          chi.realization.representation (linearPairUpper F k a g) (linearPairEta F k a p g)) ∧
        ∃ P : CyclotomicMatchedPairRealization SL chi.realization (automorphisms chi),
          ∃ E : linearPairLower F k a p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
            (∀ m, P.pair.alpha.character (E m) = linearPairBeta F k a p g chi ht m) := by
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    Matrix.SpecialLinearGroup.toGL (U).subtype rho eta0 htotal
  have hi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta0 rho := hp.1.trans_ne one_ne_zero
  have hs := linear_realization_multiplicity F k a p theta0 hp.2
  have hupper := SourceUniformSelectedFieldsR6.linear_chi_field_le
    h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
    hSL t hlam theta0 hi hs htotal
  have hbeta : (linearBeta F k a p theta0 hp.2).field = cyclotomicField r ⊔ cyclotomicField p := by
    subst a
    exact SourceUniformCanonicalBetaFieldsR6.linear_beta_field_eq
      h hbasis hJordan hGL hsep F L p ψ k hkp lam hstable t hlam _ hi hp.2 hk hSL htotal
  have hfield : (theta0).field ≤ (linearBeta F k a p theta0 hp.2).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.uniform_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p ψ k hkp lam a ha hstable hn 
    theta0 htotal hi hp.2
  have hproper := (linear_geometry F k a p hk (by omega)).2
  obtain ⟨g, he, ht, hbf, hcf, hm, hprod, hirr, P, E, hE, hv⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a)))
      U eta0 rho theta0 chi hi hAbove hs hproduct hproper hfield hOmega hLower
  exact ⟨g, he.trans (linear_eta_field F k a p hk (by omega)), ht,
    hbf.symm.trans hbeta, hcf, hm, hprod, hirr, P, E, hE, hv⟩

end Uniform

section Unequal
open OrdinaryUnequalSelectorCoordinatesR6 OrdinaryUnequalConstituentPairsR6
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)
   (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) = 1)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b)))]
  

local notation "rho" => linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)
local notation "SL" => Matrix.SpecialLinearGroup (Fin (rank k a b)) F
local notation "U" => linearUpper F k a b hab
local notation "eta0" => linearEta F k a b hab p
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype U) rho eta0 htotal
local notation "r" => Nat.gcd k (Nat.card F - 1) / Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs

local instance (chi : Irr SL) : Nonempty (Fin chi.realization.dimension) :=
  ⟨⟨0, chi.realization.degree_pos⟩⟩
local instance (chi : Irr SL) : Representation.IsIrreducible chi.realization.representation :=
  chi.realization.irreducible

include hsep hlam hSL hKL htotal in
theorem unequal_small_every_source_selector
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 U eta0))
    (chi : Irr SL) (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (hrsmall : r ≤ 2) :
    ∃ g : StandardLinearInductionR3.generalLinear F (rank k a b),
      (linearPairEta F k a b hab p g).field = cyclotomicField p ∧
      ∃ ht : characterInnerProduct (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
          (chi.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype) = 1,
        (linearPairBeta F k a b hab p g chi ht).field = cyclotomicField p ∧
        chi.field ≤ (linearPairBeta F k a b hab p g chi ht).field ∧
        linearPairLower F k a b hab p g < ⊤ ∧
        InnerProduct (automorphisms chi)
          (lowerAutomorphisms chi (linearPairUpper F k a b hab g) (linearPairEta F k a b hab p g)) ∧
        Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
          chi.realization.representation (linearPairUpper F k a b hab g) (linearPairEta F k a b hab p g)) ∧
        ∃ P : CyclotomicMatchedPairRealization SL chi.realization (automorphisms chi),
          ∃ E : linearPairLower F k a b hab p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(E m).val, (E m).property.1⟩ = m.val) ∧
            (∀ m, P.pair.alpha.character (E m) = linearPairBeta F k a b hab p g chi ht m) := by
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    Matrix.SpecialLinearGroup.toGL (U).subtype rho eta0 htotal
  have hi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta0 rho := hp.1.trans_ne one_ne_zero
  have hs := linear_realization_multiplicity F k a b hab p theta0 hp.2
  have hupper := SourceUnequalSelectedFieldsR6.linear_chi_field_le
    h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
    hSL t hlam theta0 hi hs htotal
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq] at hupper
  have hbds := linear_beta_field_bounds F k a b hab p theta0 hp.2 (NeZero.pos k) hb
  have hbeta : (linearBeta F k a b hab p theta0 hp.2).field = cyclotomicField p :=
    le_antisymm (hbds.2.trans (sup_le hupper le_rfl)) hbds.1
  have hfield : (theta0).field ≤ (linearBeta F k a b hab p theta0 hp.2).field := hupper.trans hbds.1
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.unequal_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p ψ k h2kp lam a b ha hb hab hstable 
    theta0 htotal hi hp.2
  have hproper := (linear_geometry F k a b hab p (NeZero.pos k) hb).2
  obtain ⟨g, he, ht, hbf, hcf, hm, hprod, hirr, P, E, hE, hv⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a b)))
      U eta0 rho theta0 chi hi hAbove hs hproduct hproper hfield hOmega hLower
  exact ⟨g, he.trans (linear_eta_field F k a b hab p (NeZero.pos k) hb), ht,
    hbf.symm.trans hbeta, hcf, hm, hprod, hirr, P, E, hE, hv⟩

end Unequal

end Feit.SourceLinearAllMatchedCasesR6
