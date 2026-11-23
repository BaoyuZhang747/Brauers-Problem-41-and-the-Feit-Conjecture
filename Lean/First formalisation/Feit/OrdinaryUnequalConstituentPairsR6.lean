import Feit.OrdinaryKernelSelectedConjugationR6
import Feit.OrdinaryUnequalSelectorCoordinatesR6
import Feit.SourcePacketCriterionR6
import Feit.SourcePacketTwoColourR6

/-! Every original restriction constituent of the literal unequal two-colour
character admits a conjugate of the actual row-sum U1/eta pair. The pair,
proper stabilizer and selected beta are constructed in that SAME original
SL/SU character. Both colours, a>b>=1, k>=1, original lambda, psi and unitary
embedding are retained. The original total eta restriction multiplicity one
remains OPEN and explicit; no wavefront identification, selected character or
comparison premise is introduced. Source: unequal_staircases.tex 94--119,
187--201 and 232--247. The full automorphism supplement remains separate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnequalConstituentPairsR6
open OrdinaryUnequalSelectorCoordinatesR6 FiniteSourceTwoColourTorusR6
open OrdinaryUniformRootCosetR6 SourcePacketTwoColourR6
open FullGreenCharacterFormulaInputR4 SourcePacketCriterionR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2
open OrdinaryUniformSelectorGeometryR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

section LinearObjects
variable (F : Type) [Field F] [Finite F] (k a b : ℕ) (hab : b < a)

def linearConjugation (g : StandardLinearInductionR3.generalLinear F (rank k a b)) :
    MulAut (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) :=
  OrdinaryKernelSelectedConjugationR6.conjugation Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a b))) g

theorem linearConjugation_original (g : StandardLinearInductionR3.generalLinear F (rank k a b))
    (x : Matrix.SpecialLinearGroup (Fin (rank k a b)) F) :
    Matrix.SpecialLinearGroup.toGL (linearConjugation F k a b g x) =
      g * Matrix.SpecialLinearGroup.toGL x * g⁻¹ :=
  OrdinaryKernelSelectedConjugationR6.conjugation_original _ _ _ _ g x

def linearPairUpper (g : StandardLinearInductionR3.generalLinear F (rank k a b)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) :=
  OrdinarySelectorCoordinateTransportR6.upper (linearConjugation F k a b g) (linearUpper F k a b hab)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def linearPairEta (g : StandardLinearInductionR3.generalLinear F (rank k a b)) :
    Irr (linearPairUpper F k a b hab g) :=
  OrdinarySelectorCoordinateTransportR6.eta (linearConjugation F k a b g)
    (linearUpper F k a b hab) (linearEta F k a b hab p)

abbrev linearPairLower (g : StandardLinearInductionR3.generalLinear F (rank k a b)) :=
  originalLower (linearPairUpper F k a b hab g) (linearPairEta F k a b hab p g)

def linearPairBeta (g : StandardLinearInductionR3.generalLinear F (rank k a b))
    (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
    (hselect : characterInnerProduct (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
      (χ.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype) = 1) :
    Irr (linearPairLower F k a b hab p g) :=
  beta χ.realization.representation (linearPairUpper F k a b hab g) (linearPairEta F k a b hab p g) hselect
end LinearObjects

section UnitaryObjects
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a b : ℕ) (hab : b < a)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unitaryConjugation (g : standardGU F K hquad (rank k a b)) :
    MulAut (standardSU F K hquad (rank k a b)) :=
  OrdinaryKernelSelectedConjugationR6.conjugation
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a b))
    (toGU F K hquad (rank k a b))
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a b)) g

theorem unitaryConjugation_original (g : standardGU F K hquad (rank k a b))
    (x : standardSU F K hquad (rank k a b)) :
    toGU F K hquad (rank k a b) (unitaryConjugation F K hquad k a b g x) =
      g * toGU F K hquad (rank k a b) x * g⁻¹ :=
  OrdinaryKernelSelectedConjugationR6.conjugation_original _ _ _ _ g x

def unitaryPairUpper (g : standardGU F K hquad (rank k a b)) :
    Subgroup (standardSU F K hquad (rank k a b)) :=
  OrdinarySelectorCoordinateTransportR6.upper (unitaryConjugation F K hquad k a b g)
    (unitaryUpper F K hquad k a b hab)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def unitaryPairEta (g : standardGU F K hquad (rank k a b)) :
    Irr (unitaryPairUpper F K hquad k a b hab g) :=
  OrdinarySelectorCoordinateTransportR6.eta (unitaryConjugation F K hquad k a b g)
    (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)

abbrev unitaryPairLower (g : standardGU F K hquad (rank k a b)) :=
  originalLower (unitaryPairUpper F K hquad k a b hab g) (unitaryPairEta F K hquad k a b hab p g)

def unitaryPairBeta (g : standardGU F K hquad (rank k a b))
    (χ : Irr (standardSU F K hquad (rank k a b)))
    (hselect : characterInnerProduct
      (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
      (χ.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype) = 1) :
    Irr (unitaryPairLower F K hquad k a b hab p g) :=
  beta χ.realization.representation (unitaryPairUpper F K hquad k a b hab g)
    (unitaryPairEta F K hquad k a b hab p g) hselect
end UnitaryObjects

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hχ : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
  (htotal : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) = 1)

include hχ htotal in
theorem linear_exists_pair_for_constituent :
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k a b))
      (hselect : characterInnerProduct (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
        (χ.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype) = 1),
      (linearPairEta F k a b hab p g).field = cyclotomicField p ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) ≤ linearPairLower F k a b hab p g ∧
      linearPairLower F k a b hab p g < ⊤ ∧
      cyclotomicField p ≤ (linearPairBeta F k a b hab p g χ hselect).field ∧
      (linearPairBeta F k a b hab p g χ hselect).field ≤ χ.field ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
        linearPairBeta F k a b hab p g χ hselect (centerInclusion _ _ z) /
          linearPairBeta F k a b hab p g χ hselect 1 = χ z.val / χ 1 := by
  obtain ⟨g, hs, hf, hp⟩ := OrdinaryKernelSelectedConjugationR6.exists_selected_pair_for_constituent
    Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a b)))
    (linearUpper F k a b hab) (linearEta F k a b hab p) _ χ htotal hχ
    (linear_geometry F k a b hab p (NeZero.pos k) hb).2
  have hchar : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  have hselect : characterInnerProduct (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
      (χ.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype) = 1 := by
    rw [hchar]
    exact hs
  have hfield : (linearPairEta F k a b hab p g).field = cyclotomicField p :=
    hf.trans (linear_eta_field F k a b hab p (NeZero.pos k) hb)
  have hbnd := beta_field_bounds χ.realization.representation
    (linearPairUpper F k a b hab g) (linearPairEta F k a b hab p g) hselect
  change (linearPairEta F k a b hab p g).field ≤ (linearPairBeta F k a b hab p g χ hselect).field ∧
    (linearPairBeta F k a b hab p g χ hselect).field ≤
      characterField χ.realization.representation.character ⊔ (linearPairEta F k a b hab p g).field at hbnd
  rw [hfield, hchar] at hbnd
  exact ⟨g, hselect, hfield, center_le_originalLower _ _, hp, hbnd.1, hbnd.2,
    fun z => beta_normalized_center _ _ χ hselect z⟩
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a) (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (χ : Irr (standardSU F K hquad (rank k a b)))
  (hχ : Irr.LiesAbove (toGU F K hquad (rank k a b)) χ
    (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
  (htotal : characterInnerProduct
    (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘
        (toGU F K hquad (rank k a b)) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

include hχ htotal in
theorem unitary_exists_pair_for_constituent :
    ∃ (g : standardGU F K hquad (rank k a b))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
        (χ.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype) = 1),
      (unitaryPairEta F K hquad k a b hab p g).field = cyclotomicField p ∧
      Subgroup.center (standardSU F K hquad (rank k a b)) ≤ unitaryPairLower F K hquad k a b hab p g ∧
      unitaryPairLower F K hquad k a b hab p g < ⊤ ∧
      cyclotomicField p ≤ (unitaryPairBeta F K hquad k a b hab p g χ hselect).field ∧
      (unitaryPairBeta F K hquad k a b hab p g χ hselect).field ≤ χ.field ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k a b)),
        unitaryPairBeta F K hquad k a b hab p g χ hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k a b hab p g χ hselect 1 = χ z.val / χ 1 := by
  obtain ⟨g, hs, hf, hp⟩ := OrdinaryKernelSelectedConjugationR6.exists_selected_pair_for_constituent
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a b))
    (toGU F K hquad (rank k a b))
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a b))
    (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p) _ χ htotal hχ
    (unitary_geometry F K hquad k a b hab p (NeZero.pos k) hb).2
  have hchar : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  have hselect : characterInnerProduct
      (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
      (χ.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype) = 1 := by
    rw [hchar]
    exact hs
  have hfield : (unitaryPairEta F K hquad k a b hab p g).field = cyclotomicField p :=
    hf.trans (unitary_eta_field F K hquad k a b hab p (NeZero.pos k) hb)
  have hbnd := beta_field_bounds χ.realization.representation
    (unitaryPairUpper F K hquad k a b hab g) (unitaryPairEta F K hquad k a b hab p g) hselect
  change (unitaryPairEta F K hquad k a b hab p g).field ≤
      (unitaryPairBeta F K hquad k a b hab p g χ hselect).field ∧
    (unitaryPairBeta F K hquad k a b hab p g χ hselect).field ≤
      characterField χ.realization.representation.character ⊔
        (unitaryPairEta F K hquad k a b hab p g).field at hbnd
  rw [hfield, hchar] at hbnd
  exact ⟨g, hselect, hfield, center_le_originalLower _ _, hp, hbnd.1, hbnd.2,
    fun z => beta_normalized_center _ _ χ hselect z⟩
end Unitary
end Feit.OrdinaryUnequalConstituentPairsR6
