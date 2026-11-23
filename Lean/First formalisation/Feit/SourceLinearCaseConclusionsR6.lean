import Feit.SourceLinearAllMatchedCasesR6
import Feit.SourceConstituentConclusionAssemblyR6
import Feit.SourceUniformAllConstituentFieldsR6
import Feit.SourceUnequalAllConstituentFieldsR6

/-! Full literal source conclusions in three GL cases: uniform a=1,
uniform r<=2, and unequal r<=2. Every original restriction constituent
has an actual full-stabilizer matched realization with both required field
equalities and the characteristic-two field assertion. Source theta and
selection are internally constructed from the explicit OPEN total1 premise.
The exact two Brauer inputs belong to that constructed source cover; the
same cover is transported to arbitrary constituents. No new manuscript
result is designated a literature assumption, and total1 is not proved here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceLinearCaseConclusionsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 FiniteMatrixPrimaryOrbitsR3 OrdinaryUniformRootCosetR6
open SelectorStabilizerGeometryR2 SourceLinearMatchedCasesR6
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
theorem uniform_small_linearConclusion
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 U eta0))
    (hrsmall : r ≤ 2) :
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rho r p := by
  intro chi hAbove
  obtain ⟨g, _, ht, hbeta, _, _, _, _, P, E, _, hv⟩ :=
    SourceLinearAllMatchedCasesR6.uniform_small_every_source_selector
      h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam htotal hKL hn hOmega hLower chi hAbove hrsmall
  have hjoin := SourceUniformAllConstituentFieldsR6.linear_constituent_field_join
    h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
    hSL t hlam htotal chi hAbove
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  have hbeta' : (linearPairBeta F k a p g chi ht).field =
      cyclotomicField r ⊔ cyclotomicField p := by
    rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq]
    exact hbeta
  exact SourceConstituentConclusionAssemblyR6.of_beta chi r p
    (linearPairBeta F k a p g chi ht) P E hv hbeta' hjoin

include hsep hlam hSL hKL htotal hk hn in
theorem uniform_one_linearConclusion
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 U eta0))
    (haone : a = 1) :
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rho r p := by
  intro chi hAbove
  obtain ⟨g, _, ht, hbeta, _, _, _, _, P, E, _, hv⟩ :=
    SourceLinearAllMatchedCasesR6.uniform_one_every_source_selector
      h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam htotal hKL hn hOmega hLower chi hAbove haone
  have hjoin := SourceUniformAllConstituentFieldsR6.linear_constituent_field_join
    h hbasis hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
    hSL t hlam htotal chi hAbove
  exact SourceConstituentConclusionAssemblyR6.of_beta chi r p
    (linearPairBeta F k a p g chi ht) P E hv hbeta hjoin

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
theorem unequal_small_linearConclusion
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 U eta0))
    (hrsmall : r ≤ 2) :
    SourceUniformConclusionR6.LinearConclusion F (rank k a b) rho r p := by
  intro chi hAbove
  obtain ⟨g, _, ht, hbeta, _, _, _, _, P, E, _, hv⟩ :=
    SourceLinearAllMatchedCasesR6.unequal_small_every_source_selector
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam htotal hKL hOmega hLower chi hAbove hrsmall
  have hjoin := SourceUnequalAllConstituentFieldsR6.linear_constituent_field_join
    h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
    hSL t hlam htotal chi hAbove
  have hr := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  have hbeta' : (linearPairBeta F k a b hab p g chi ht).field =
      cyclotomicField r ⊔ cyclotomicField p := by
    rw [SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall, bot_sup_eq]
    exact hbeta
  exact SourceConstituentConclusionAssemblyR6.of_beta chi r p
    (linearPairBeta F k a b hab p g chi ht) P E hv hbeta' hjoin

end Unequal

end Feit.SourceLinearCaseConclusionsR6
