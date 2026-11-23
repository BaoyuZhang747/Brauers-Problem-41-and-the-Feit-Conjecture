import Feit.ActualScalarFamilyRankReconstructionR6
import Feit.SourcePacketCriterionR6

/-! The reconstructed actual scalar families give the SAME canonical
full Green character after the proved rank equality. Literal SL/SU restriction
constituents are transported by the equality-induced matrix equivalence.
Only the original formula realization inputs occur; there is no injectivity,
exhaustion, character comparison, or geometric-rho hypothesis.
Source: typea_assembly.tex 22--37 and 39--63. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarFamilyCharactersR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

def linearRankEquiv (F : Type) [Field F] {n m : ℕ} (hrank : n=m) :
    (Matrix (Fin n) (Fin n) F)ˣ ≃* (Matrix (Fin m) (Fin m) F)ˣ := by
  subst m
  exact MulEquiv.refl _

def linearSpecialRankEquiv (F : Type) [Field F] {n m : ℕ} (hrank : n=m) :
    Matrix.SpecialLinearGroup (Fin n) F ≃* Matrix.SpecialLinearGroup (Fin m) F := by
  subst m
  exact MulEquiv.refl _

def unitaryRankEquiv (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) {n m : ℕ} (hrank : n=m) :
    standardGU F K hquad n ≃* standardGU F K hquad m := by
  subst m
  exact MulEquiv.refl _

def unitarySpecialRankEquiv (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) {n m : ℕ} (hrank : n=m) :
    standardSU F K hquad n ≃* standardSU F K hquad m := by
  subst m
  exact MulEquiv.refl _

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem linear_uniform_character (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : k.Coprime p) (a : ℕ) (ha : 0<a) (hstable : Stable (scalarFrobenius F L) k c)
    (hrank : n=OrdinaryUniformTorusLabelR6.rank k a) (lam : LinearScalarLabels F L n)
    (hlabel : pointLabel L (scalarFrobenius F L) n.factorial n lam=(fun x => if x ∈ coset k c then staircase a else ⊥)) :
    linearRho h hb hJordan hGL F L n hn p psi lam =
      VirtualFiberProduct.pullbackIrr (linearRankEquiv F hrank)
        (linearRho h hb hJordan hGL F L (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
        (OrdinaryUniformTorusLabelR6.labels (scalarFrobenius F L) k c hstable a F p psi hkp ha)) := by
  have he := ActualScalarFamilyRankReconstructionR6.uniform_cast
    F L p psi (scalarFrobenius F L) n k c hkp a ha hstable hrank lam hlabel
  subst n
  have heq : lam=OrdinaryUniformTorusLabelR6.labels (scalarFrobenius F L) k c hstable a F p psi hkp ha := eq_of_heq he
  rw [heq]
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply]
  rfl

theorem linear_uniform_constituent (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : k.Coprime p) (a : ℕ) (ha : 0<a) (hstable : Stable (scalarFrobenius F L) k c)
    (hrank : n=OrdinaryUniformTorusLabelR6.rank k a) (lam : LinearScalarLabels F L n)
    (hlabel : pointLabel L (scalarFrobenius F L) n.factorial n lam=(fun x => if x ∈ coset k c then staircase a else ⊥))
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (linearRho h hb hJordan hGL F L n hn p psi lam) ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
        (VirtualFiberProduct.pullbackIrr (linearSpecialRankEquiv F hrank).symm chi)
        (linearRho h hb hJordan hGL F L (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
        (OrdinaryUniformTorusLabelR6.labels (scalarFrobenius F L) k c hstable a F p psi hkp ha)) := by
  have he := ActualScalarFamilyRankReconstructionR6.uniform_cast
    F L p psi (scalarFrobenius F L) n k c hkp a ha hstable hrank lam hlabel
  subst n
  have heq : lam=OrdinaryUniformTorusLabelR6.labels (scalarFrobenius F L) k c hstable a F p psi hkp ha := eq_of_heq he
  rw [heq]
  have hc : VirtualFiberProduct.pullbackIrr
      (linearSpecialRankEquiv F (rfl : OrdinaryUniformTorusLabelR6.rank k a=OrdinaryUniformTorusLabelR6.rank k a)).symm chi=chi := by
    apply Irr.ext
    intro g
    rw [VirtualFiberProduct.pullbackIrr_apply]
    rfl
  rw [hc]

theorem linear_unequal_character (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hstable : Stable (scalarFrobenius F L) k c)
    (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b) (lam : LinearScalarLabels F L n)
    (hlabel : pointLabel L (scalarFrobenius F L) n.factorial n lam=FiniteSourceTwoColourTorusR6.scalarColour k c a b) :
    linearRho h hb hJordan hGL F L n hn p psi lam =
      VirtualFiberProduct.pullbackIrr (linearRankEquiv F hrank)
        (linearRho h hb hJordan hGL F L (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos ha hbpos) p psi
        (FiniteSourceTwoColourTorusR6.labels (scalarFrobenius F L) k c hstable F p psi hkp a b ha hbpos)) := by
  have he := ActualScalarFamilyRankReconstructionR6.unequal_cast
    F L p psi (scalarFrobenius F L) n k c hkp a b ha hbpos hstable hrank lam hlabel
  subst n
  have heq : lam=FiniteSourceTwoColourTorusR6.labels (scalarFrobenius F L) k c hstable F p psi hkp a b ha hbpos := eq_of_heq he
  rw [heq]
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply]
  rfl

theorem linear_unequal_constituent (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hstable : Stable (scalarFrobenius F L) k c)
    (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b) (lam : LinearScalarLabels F L n)
    (hlabel : pointLabel L (scalarFrobenius F L) n.factorial n lam=FiniteSourceTwoColourTorusR6.scalarColour k c a b)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (linearRho h hb hJordan hGL F L n hn p psi lam) ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
        (VirtualFiberProduct.pullbackIrr (linearSpecialRankEquiv F hrank).symm chi)
        (linearRho h hb hJordan hGL F L (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos ha hbpos) p psi
        (FiniteSourceTwoColourTorusR6.labels (scalarFrobenius F L) k c hstable F p psi hkp a b ha hbpos)) := by
  have he := ActualScalarFamilyRankReconstructionR6.unequal_cast
    F L p psi (scalarFrobenius F L) n k c hkp a b ha hbpos hstable hrank lam hlabel
  subst n
  have heq : lam=FiniteSourceTwoColourTorusR6.labels (scalarFrobenius F L) k c hstable F p psi hkp a b ha hbpos := eq_of_heq he
  rw [heq]
  have hc : VirtualFiberProduct.pullbackIrr
      (linearSpecialRankEquiv F (rfl : FiniteSourceTwoColourTorusR6.rank k a b=FiniteSourceTwoColourTorusR6.rank k a b)).symm chi=chi := by
    apply Irr.ext
    intro g
    rw [VirtualFiberProduct.pullbackIrr_apply]
    rfl
  rw [hc]

end Linear

section Unitary
variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance finiteSpecial (r : ℕ) : Finite (standardSU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitary_uniform_character (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : k.Coprime p) (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k c)
    (hrank : n=OrdinaryUniformTorusLabelR6.rank k a) (lam : UnitaryScalarLabels F L n)
    (hlabel : pointLabel L (inverseFrobenius F L) n.factorial n lam=(fun x => if x ∈ coset k c then staircase a else ⊥)) :
    unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam =
      VirtualFiberProduct.pullbackIrr (unitaryRankEquiv F K hquad hrank)
        (unitaryRho h hb hJordan hGU F K L hquad e (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
        (OrdinaryUniformTorusLabelR6.labels (inverseFrobenius F L) k c hstable a F p psi hkp ha)) := by
  have he := ActualScalarFamilyRankReconstructionR6.uniform_cast
    F L p psi (inverseFrobenius F L) n k c hkp a ha hstable hrank lam hlabel
  subst n
  have heq : lam=OrdinaryUniformTorusLabelR6.labels (inverseFrobenius F L) k c hstable a F p psi hkp ha := eq_of_heq he
  rw [heq]
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply]
  rfl

theorem unitary_uniform_constituent (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : k.Coprime p) (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k c)
    (hrank : n=OrdinaryUniformTorusLabelR6.rank k a) (lam : UnitaryScalarLabels F L n)
    (hlabel : pointLabel L (inverseFrobenius F L) n.factorial n lam=(fun x => if x ∈ coset k c then staircase a else ⊥))
    (chi : Irr (standardSU F K hquad n)) :
    Irr.LiesAbove (toGU F K hquad n) chi (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam) ↔
      Irr.LiesAbove (toGU F K hquad (OrdinaryUniformTorusLabelR6.rank k a))
        (VirtualFiberProduct.pullbackIrr (unitarySpecialRankEquiv F K hquad hrank).symm chi)
        (unitaryRho h hb hJordan hGU F K L hquad e (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
        (OrdinaryUniformTorusLabelR6.labels (inverseFrobenius F L) k c hstable a F p psi hkp ha)) := by
  have he := ActualScalarFamilyRankReconstructionR6.uniform_cast
    F L p psi (inverseFrobenius F L) n k c hkp a ha hstable hrank lam hlabel
  subst n
  have heq : lam=OrdinaryUniformTorusLabelR6.labels (inverseFrobenius F L) k c hstable a F p psi hkp ha := eq_of_heq he
  rw [heq]
  have hc : VirtualFiberProduct.pullbackIrr
      (unitarySpecialRankEquiv F K hquad (rfl : OrdinaryUniformTorusLabelR6.rank k a=OrdinaryUniformTorusLabelR6.rank k a)).symm chi=chi := by
    apply Irr.ext
    intro g
    rw [VirtualFiberProduct.pullbackIrr_apply]
    rfl
  rw [hc]

theorem unitary_unequal_character (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hstable : Stable (inverseFrobenius F L) k c)
    (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b) (lam : UnitaryScalarLabels F L n)
    (hlabel : pointLabel L (inverseFrobenius F L) n.factorial n lam=FiniteSourceTwoColourTorusR6.scalarColour k c a b) :
    unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam =
      VirtualFiberProduct.pullbackIrr (unitaryRankEquiv F K hquad hrank)
        (unitaryRho h hb hJordan hGU F K L hquad e (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos ha hbpos) p psi
        (FiniteSourceTwoColourTorusR6.labels (inverseFrobenius F L) k c hstable F p psi hkp a b ha hbpos)) := by
  have he := ActualScalarFamilyRankReconstructionR6.unequal_cast
    F L p psi (inverseFrobenius F L) n k c hkp a b ha hbpos hstable hrank lam hlabel
  subst n
  have heq : lam=FiniteSourceTwoColourTorusR6.labels (inverseFrobenius F L) k c hstable F p psi hkp a b ha hbpos := eq_of_heq he
  rw [heq]
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply]
  rfl

theorem unitary_unequal_constituent (n : ℕ) (hn : 0<n) (k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hstable : Stable (inverseFrobenius F L) k c)
    (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b) (lam : UnitaryScalarLabels F L n)
    (hlabel : pointLabel L (inverseFrobenius F L) n.factorial n lam=FiniteSourceTwoColourTorusR6.scalarColour k c a b)
    (chi : Irr (standardSU F K hquad n)) :
    Irr.LiesAbove (toGU F K hquad n) chi (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam) ↔
      Irr.LiesAbove (toGU F K hquad (FiniteSourceTwoColourTorusR6.rank k a b))
        (VirtualFiberProduct.pullbackIrr (unitarySpecialRankEquiv F K hquad hrank).symm chi)
        (unitaryRho h hb hJordan hGU F K L hquad e (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos ha hbpos) p psi
        (FiniteSourceTwoColourTorusR6.labels (inverseFrobenius F L) k c hstable F p psi hkp a b ha hbpos)) := by
  have he := ActualScalarFamilyRankReconstructionR6.unequal_cast
    F L p psi (inverseFrobenius F L) n k c hkp a b ha hbpos hstable hrank lam hlabel
  subst n
  have heq : lam=FiniteSourceTwoColourTorusR6.labels (inverseFrobenius F L) k c hstable F p psi hkp a b ha hbpos := eq_of_heq he
  rw [heq]
  have hc : VirtualFiberProduct.pullbackIrr
      (unitarySpecialRankEquiv F K hquad (rfl : FiniteSourceTwoColourTorusR6.rank k a b=FiniteSourceTwoColourTorusR6.rank k a b)).symm chi=chi := by
    apply Irr.ext
    intro g
    rw [VirtualFiberProduct.pullbackIrr_apply]
    rfl
  rw [hc]

end Unitary

end Feit.ActualScalarFamilyCharactersR6
