import Feit.OrdinaryKernelSelectedConjugationR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.SourcePacketCriterionR6
import Feit.OrdinaryUniformActualLabelsR6

/-! A literal conjugate of the actual uniform U1/eta pair selects EVERY
original SL/SU restriction constituent. The ambient conjugator is constructed
by Clifford conjugacy from the proved selection-existence theorem. Its pair
has eta field Q(zeta_p), a proper actual stabilizer containing the center,
and an actual irreducible beta selected inside that same original chi.
The total source eta restriction multiplicity one remains an explicit OPEN
manuscript obligation. No selected chi, pair comparison or matched-pair
conclusion is supplied as input. Source: uniform_staircases.tex 128--151. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUniformConstituentPairsR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformActualLabelsR6
open FullGreenCharacterFormulaInputR4 SourcePacketCriterionR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2
open OrdinaryUniformSelectorGeometryR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

section LinearObjects
variable (F : Type) [Field F] [Finite F] (k a : ℕ)

def linearConjugation (g : StandardLinearInductionR3.generalLinear F (rank k a)) :
    MulAut (Matrix.SpecialLinearGroup (Fin (rank k a)) F) :=
  OrdinaryKernelSelectedConjugationR6.conjugation Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a))) g

theorem linearConjugation_original (g : StandardLinearInductionR3.generalLinear F (rank k a))
    (x : Matrix.SpecialLinearGroup (Fin (rank k a)) F) :
    Matrix.SpecialLinearGroup.toGL (linearConjugation F k a g x) =
      g * Matrix.SpecialLinearGroup.toGL x * g⁻¹ :=
  OrdinaryKernelSelectedConjugationR6.conjugation_original _ _ _ _ g x

def linearPairUpper (g : StandardLinearInductionR3.generalLinear F (rank k a)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin (rank k a)) F) :=
  OrdinarySelectorCoordinateTransportR6.upper (linearConjugation F k a g) (linearUpper F k a)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def linearPairEta (g : StandardLinearInductionR3.generalLinear F (rank k a)) :
    Irr (linearPairUpper F k a g) :=
  OrdinarySelectorCoordinateTransportR6.eta (linearConjugation F k a g)
    (linearUpper F k a) (linearEta F k a p)

abbrev linearPairLower (g : StandardLinearInductionR3.generalLinear F (rank k a)) :=
  originalLower (linearPairUpper F k a g) (linearPairEta F k a p g)

def linearPairBeta (g : StandardLinearInductionR3.generalLinear F (rank k a))
    (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
    (hselect : characterInnerProduct (linearPairEta F k a p g : linearPairUpper F k a g → ℂ)
      (χ.realization.representation.character ∘ (linearPairUpper F k a g).subtype) = 1) :
    Irr (linearPairLower F k a p g) :=
  beta χ.realization.representation (linearPairUpper F k a g) (linearPairEta F k a p g) hselect
end LinearObjects

section UnitaryObjects
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a : ℕ)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unitaryConjugation (g : standardGU F K hquad (rank k a)) :
    MulAut (standardSU F K hquad (rank k a)) :=
  OrdinaryKernelSelectedConjugationR6.conjugation
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a))
    (toGU F K hquad (rank k a))
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a))
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a)) g

theorem unitaryConjugation_original (g : standardGU F K hquad (rank k a))
    (x : standardSU F K hquad (rank k a)) :
    toGU F K hquad (rank k a) (unitaryConjugation F K hquad k a g x) =
      g * toGU F K hquad (rank k a) x * g⁻¹ :=
  OrdinaryKernelSelectedConjugationR6.conjugation_original _ _ _ _ g x

def unitaryPairUpper (g : standardGU F K hquad (rank k a)) :
    Subgroup (standardSU F K hquad (rank k a)) :=
  OrdinarySelectorCoordinateTransportR6.upper (unitaryConjugation F K hquad k a g)
    (unitaryUpper F K hquad k a)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def unitaryPairEta (g : standardGU F K hquad (rank k a)) :
    Irr (unitaryPairUpper F K hquad k a g) :=
  OrdinarySelectorCoordinateTransportR6.eta (unitaryConjugation F K hquad k a g)
    (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)

abbrev unitaryPairLower (g : standardGU F K hquad (rank k a)) :=
  originalLower (unitaryPairUpper F K hquad k a g) (unitaryPairEta F K hquad k a p g)

def unitaryPairBeta (g : standardGU F K hquad (rank k a))
    (χ : Irr (standardSU F K hquad (rank k a)))
    (hselect : characterInnerProduct
      (unitaryPairEta F K hquad k a p g : unitaryPairUpper F K hquad k a g → ℂ)
      (χ.realization.representation.character ∘ (unitaryPairUpper F K hquad k a g).subtype) = 1) :
    Irr (unitaryPairLower F K hquad k a p g) :=
  beta χ.realization.representation (unitaryPairUpper F K hquad k a g)
    (unitaryPairEta F K hquad k a p g) hselect
end UnitaryObjects

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hχ : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) = 1)

include hk hχ htotal in
theorem linear_exists_pair_for_constituent :
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k a))
      (hselect : characterInnerProduct (linearPairEta F k a p g : linearPairUpper F k a g → ℂ)
        (χ.realization.representation.character ∘ (linearPairUpper F k a g).subtype) = 1),
      (linearPairEta F k a p g).field = cyclotomicField p ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a)) F) ≤ linearPairLower F k a p g ∧
      linearPairLower F k a p g < ⊤ ∧
      cyclotomicField p ≤ (linearPairBeta F k a p g χ hselect).field ∧
      (linearPairBeta F k a p g χ hselect).field ≤ χ.field ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a)) F),
        linearPairBeta F k a p g χ hselect (centerInclusion _ _ z) /
          linearPairBeta F k a p g χ hselect 1 = χ z.val / χ 1 := by
  obtain ⟨g, hs, hf, hp⟩ := OrdinaryKernelSelectedConjugationR6.exists_selected_pair_for_constituent
    Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a)))
    (linearUpper F k a) (linearEta F k a p) _ χ htotal hχ
    (linear_geometry F k a p hk (by omega)).2
  have hchar : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  have hselect : characterInnerProduct (linearPairEta F k a p g : linearPairUpper F k a g → ℂ)
      (χ.realization.representation.character ∘ (linearPairUpper F k a g).subtype) = 1 := by
    rw [hchar]
    exact hs
  have hfield : (linearPairEta F k a p g).field = cyclotomicField p :=
    hf.trans (linear_eta_field F k a p hk (by omega))
  have hbnd := beta_field_bounds χ.realization.representation
    (linearPairUpper F k a g) (linearPairEta F k a p g) hselect
  change (linearPairEta F k a p g).field ≤ (linearPairBeta F k a p g χ hselect).field ∧
    (linearPairBeta F k a p g χ hselect).field ≤
      characterField χ.realization.representation.character ⊔ (linearPairEta F k a p g).field at hbnd
  rw [hfield, hchar] at hbnd
  exact ⟨g, hselect, hfield, center_le_originalLower _ _, hp, hbnd.1, hbnd.2,
    fun z => beta_normalized_center _ _ χ hselect z⟩
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (χ : Irr (standardSU F K hquad (rank k a)))
  (hχ : Irr.LiesAbove (toGU F K hquad (rank k a)) χ
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
  (htotal : characterInnerProduct
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘
        (toGU F K hquad (rank k a)) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include hk hχ htotal in
theorem unitary_exists_pair_for_constituent :
    ∃ (g : standardGU F K hquad (rank k a))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k a p g : unitaryPairUpper F K hquad k a g → ℂ)
        (χ.realization.representation.character ∘ (unitaryPairUpper F K hquad k a g).subtype) = 1),
      (unitaryPairEta F K hquad k a p g).field = cyclotomicField p ∧
      Subgroup.center (standardSU F K hquad (rank k a)) ≤ unitaryPairLower F K hquad k a p g ∧
      unitaryPairLower F K hquad k a p g < ⊤ ∧
      cyclotomicField p ≤ (unitaryPairBeta F K hquad k a p g χ hselect).field ∧
      (unitaryPairBeta F K hquad k a p g χ hselect).field ≤ χ.field ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k a)),
        unitaryPairBeta F K hquad k a p g χ hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k a p g χ hselect 1 = χ z.val / χ 1 := by
  obtain ⟨g, hs, hf, hp⟩ := OrdinaryKernelSelectedConjugationR6.exists_selected_pair_for_constituent
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a))
    (toGU F K hquad (rank k a))
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a))
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a))
    (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p) _ χ htotal hχ
    (unitary_geometry F K hquad k a p hk (by omega)).2
  have hchar : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  have hselect : characterInnerProduct
      (unitaryPairEta F K hquad k a p g : unitaryPairUpper F K hquad k a g → ℂ)
      (χ.realization.representation.character ∘ (unitaryPairUpper F K hquad k a g).subtype) = 1 := by
    rw [hchar]
    exact hs
  have hfield : (unitaryPairEta F K hquad k a p g).field = cyclotomicField p :=
    hf.trans (unitary_eta_field F K hquad k a p hk (by omega))
  have hbnd := beta_field_bounds χ.realization.representation
    (unitaryPairUpper F K hquad k a g) (unitaryPairEta F K hquad k a p g) hselect
  change (unitaryPairEta F K hquad k a p g).field ≤
      (unitaryPairBeta F K hquad k a p g χ hselect).field ∧
    (unitaryPairBeta F K hquad k a p g χ hselect).field ≤
      characterField χ.realization.representation.character ⊔
        (unitaryPairEta F K hquad k a p g).field at hbnd
  rw [hfield, hchar] at hbnd
  exact ⟨g, hselect, hfield, center_le_originalLower _ _, hp, hbnd.1, hbnd.2,
    fun z => beta_normalized_center _ _ χ hselect z⟩
end Unitary
end Feit.OrdinaryUniformConstituentPairsR6
