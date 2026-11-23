import Feit.SourceUniformCanonicalBetaFieldsR6
import Feit.OrdinaryUniformConstituentPairsR6

/-! For every actual original constituent in the uniform a=1 family,
construct an actual conjugate of the source selector pair whose beta has
field Q(zeta_r,zeta_p). Selection is constructed from the literal total
multiplicity-one condition and Clifford conjugacy. The beta lies inside the
same original chi, and its field is transported by the proved projector
trace formula from the computed canonical beta field. No chosen selected
constituent, conjugator, field equality or character comparison is assumed.
The source total multiplicity-one statement remains an OPEN obligation.
No full matched-pair proposition is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUniformConstituentBetaFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformConstituentPairsR6
open SelectorStabilizerGeometryR2 OrdinaryUniformSelectorGeometryR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k 1)) F))
  (b : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k 1)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
      (linearScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)))
  (htotal : characterInnerProduct (linearEta F k 1 p : linearUpper F k 1 → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
      (linearScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)) ∘
      Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k 1).subtype) = 1)

include hsep hk hSL hlam hAbove htotal in
theorem linear_exists_pair_beta_field :
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k 1))
      (hselect : characterInnerProduct
        (linearPairEta F k 1 p g : linearPairUpper F k 1 g → ℂ)
        (chi.realization.representation.character ∘ (linearPairUpper F k 1 g).subtype) = 1),
      (linearPairEta F k 1 p g).field = cyclotomicField p ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k 1)) F) ≤
        linearPairLower F k 1 p g ∧
      linearPairLower F k 1 p g < ⊤ ∧
      (linearPairBeta F k 1 p g chi hselect).field =
        cyclotomicField (Nat.gcd k (Nat.card F - 1) /
          Nat.gcd (Nat.gcd k (Nat.card F - 1)) b.natAbs) ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k 1)) F),
        linearPairBeta F k 1 p g chi hselect (centerInclusion _ _ z) /
          linearPairBeta F k 1 p g chi hselect 1 = chi z.val / chi 1 := by
  let rho := linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
    (linearScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)
  obtain ⟨theta, htheta, hmult⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    Matrix.SpecialLinearGroup.toGL (linearUpper F k 1).subtype rho (linearEta F k 1 p) htotal
  have hthetaAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta rho := by
    change _ ≠ 0
    rw [htheta]
    exact one_ne_zero
  obtain ⟨g, hg⟩ := OrdinaryKernelSelectedConjugationR6.constituents_pullback
    Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k 1)))
    rho theta chi hthetaAbove hAbove
  change VirtualFiberProduct.pullbackIrr (linearConjugation F k 1 g) chi = theta at hg
  have hs : characterInnerProduct (linearPairEta F k 1 p g : linearPairUpper F k 1 g → ℂ)
      ((chi : _ → ℂ) ∘ (linearPairUpper F k 1 g).subtype) = 1 := by
    have hp := OrdinarySelectorCoordinateTransportR6.restriction_pairing
      (linearConjugation F k 1 g) (linearUpper F k 1) (linearEta F k 1 p) chi
    rw [hg] at hp
    exact hp.symm.trans hmult
  have hselect : characterInnerProduct
      (linearPairEta F k 1 p g : linearPairUpper F k 1 g → ℂ)
      (chi.realization.representation.character ∘ (linearPairUpper F k 1 g).subtype) = 1 := by
    have hchar : chi.realization.representation.character = (chi : _ → ℂ) :=
      chi.realization_character
    rw [hchar]
    exact hs
  have hpbAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
      (VirtualFiberProduct.pullbackIrr (linearConjugation F k 1 g) chi) rho :=
    hg.symm ▸ hthetaAbove
  have hpbmult : characterInnerProduct (linearEta F k 1 p : linearUpper F k 1 → ℂ)
      ((VirtualFiberProduct.pullbackIrr (linearConjugation F k 1 g) chi : _ → ℂ) ∘
        (linearUpper F k 1).subtype) = 1 := hg.symm ▸ hmult
  have hf := SourceUniformCanonicalBetaFieldsR6.linear_beta_field_eq
    h hb hJordan hGL hsep F L p ψ k hkp lam hstable b hlam
    (VirtualFiberProduct.pullbackIrr (linearConjugation F k 1 g) chi)
    hpbAbove hpbmult hk hSL htotal
  have ht := OrdinarySelectorCoordinateTraceR6.beta_field_transport
    (linearConjugation F k 1 g) (linearUpper F k 1) (linearEta F k 1 p) chi hselect
  refine ⟨g, hselect, ?_, center_le_originalLower _ _, ?_, ht.symm.trans hf, ?_⟩
  · exact (OrdinarySelectorCoordinateTransportR6.eta_field
      (linearConjugation F k 1 g) (linearUpper F k 1) (linearEta F k 1 p)).trans
      (linear_eta_field F k 1 p hk (by decide))
  · exact OrdinarySelectorCoordinateTransportR6.lower_lt_top
      (linearConjugation F k 1 g) (linearUpper F k 1) (linearEta F k 1 p)
      (linear_geometry F k 1 p hk (by decide)).2
  · exact fun z => beta_normalized_center _ _ chi hselect z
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
  (hstable : Stable (inverseFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)

local instance : Finite (standardGU F K hquad (rank k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k 1)))
  (chi : Irr (standardSU F K hquad (rank k 1)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k 1)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)))
  (htotal : characterInnerProduct
    (unitaryEta F K hquad k 1 p : unitaryUpper F K hquad k 1 → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)) ∘
      toGU F K hquad (rank k 1) ∘ (unitaryUpper F K hquad k 1).subtype) = 1)

include hsep hk hSU hlam hAbove htotal in
theorem unitary_exists_pair_beta_field :
    ∃ (g : standardGU F K hquad (rank k 1))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k 1 p g : unitaryPairUpper F K hquad k 1 g → ℂ)
        (chi.realization.representation.character ∘ (unitaryPairUpper F K hquad k 1 g).subtype) = 1),
      (unitaryPairEta F K hquad k 1 p g).field = cyclotomicField p ∧
      Subgroup.center (standardSU F K hquad (rank k 1)) ≤ unitaryPairLower F K hquad k 1 p g ∧
      unitaryPairLower F K hquad k 1 p g < ⊤ ∧
      (unitaryPairBeta F K hquad k 1 p g chi hselect).field =
        cyclotomicField (Nat.gcd k (Nat.card F + 1) /
          Nat.gcd (Nat.gcd k (Nat.card F + 1)) b.natAbs) ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k 1)),
        unitaryPairBeta F K hquad k 1 p g chi hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k 1 p g chi hselect 1 = chi z.val / chi 1 := by
  let rho := unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
    (unitaryScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)
  obtain ⟨theta, htheta, hmult⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    (toGU F K hquad (rank k 1)) (unitaryUpper F K hquad k 1).subtype rho
    (unitaryEta F K hquad k 1 p) htotal
  have hthetaAbove : Irr.LiesAbove (toGU F K hquad (rank k 1)) theta rho := by
    change _ ≠ 0
    rw [htheta]
    exact one_ne_zero
  obtain ⟨g, hg⟩ := OrdinaryKernelSelectedConjugationR6.constituents_pullback
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k 1))
    (toGU F K hquad (rank k 1))
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k 1))
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k 1))
    rho theta chi hthetaAbove hAbove
  change VirtualFiberProduct.pullbackIrr (unitaryConjugation F K hquad k 1 g) chi = theta at hg
  have hs : characterInnerProduct
      (unitaryPairEta F K hquad k 1 p g : unitaryPairUpper F K hquad k 1 g → ℂ)
      ((chi : _ → ℂ) ∘ (unitaryPairUpper F K hquad k 1 g).subtype) = 1 := by
    have hp := OrdinarySelectorCoordinateTransportR6.restriction_pairing
      (unitaryConjugation F K hquad k 1 g) (unitaryUpper F K hquad k 1)
      (unitaryEta F K hquad k 1 p) chi
    rw [hg] at hp
    exact hp.symm.trans hmult
  have hselect : characterInnerProduct
      (unitaryPairEta F K hquad k 1 p g : unitaryPairUpper F K hquad k 1 g → ℂ)
      (chi.realization.representation.character ∘ (unitaryPairUpper F K hquad k 1 g).subtype) = 1 := by
    have hchar : chi.realization.representation.character = (chi : _ → ℂ) :=
      chi.realization_character
    rw [hchar]
    exact hs
  have hpbAbove : Irr.LiesAbove (toGU F K hquad (rank k 1))
      (VirtualFiberProduct.pullbackIrr (unitaryConjugation F K hquad k 1 g) chi) rho :=
    hg.symm ▸ hthetaAbove
  have hpbmult : characterInnerProduct
      (unitaryEta F K hquad k 1 p : unitaryUpper F K hquad k 1 → ℂ)
      ((VirtualFiberProduct.pullbackIrr (unitaryConjugation F K hquad k 1 g) chi : _ → ℂ) ∘
        (unitaryUpper F K hquad k 1).subtype) = 1 := hg.symm ▸ hmult
  have hf := SourceUniformCanonicalBetaFieldsR6.unitary_beta_field_eq
    h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam hstable b hlam
    (VirtualFiberProduct.pullbackIrr (unitaryConjugation F K hquad k 1 g) chi)
    hpbAbove hpbmult hk hSU htotal
  have ht := OrdinarySelectorCoordinateTraceR6.beta_field_transport
    (unitaryConjugation F K hquad k 1 g) (unitaryUpper F K hquad k 1)
    (unitaryEta F K hquad k 1 p) chi hselect
  refine ⟨g, hselect, ?_, center_le_originalLower _ _, ?_, ht.symm.trans hf, ?_⟩
  · exact (OrdinarySelectorCoordinateTransportR6.eta_field
      (unitaryConjugation F K hquad k 1 g) (unitaryUpper F K hquad k 1)
      (unitaryEta F K hquad k 1 p)).trans
      (unitary_eta_field F K hquad k 1 p hk (by decide))
  · exact OrdinarySelectorCoordinateTransportR6.lower_lt_top
      (unitaryConjugation F K hquad k 1 g) (unitaryUpper F K hquad k 1)
      (unitaryEta F K hquad k 1 p) (unitary_geometry F K hquad k 1 p hk (by decide)).2
  · exact fun z => beta_normalized_center _ _ chi hselect z
end Unitary

end Feit.SourceUniformConstituentBetaFieldsR6
