import Feit.ActualScalarFamilyCharactersR6

/-! Canonical character consequences of the actual staircase classification.
The original label supplies k, all coset/rank data and prime-to-characteristic
guards; no family-label or family-character comparison is a premise. The
explicit one-orbit and graph-fixed two-orbit alternatives remain geometric
conditions, not a claim of quasi-isolation or an exhaustive source theorem.
Source: typea_assembly.tex 22--37 and 39--63. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarClassifiedCharactersR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ActualScalarFamilyCharactersR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem linear_uniform_classification (n : ℕ) (hn : 0<n)
    (lam : LinearScalarLabels F L n) (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (c : Lˣ) (hc : c ∈ support (weight L (scalarFrobenius F L) n.factorial n lam))
    (horbit : ∀ x ∈ support (weight L (scalarFrobenius F L) n.factorial n lam), c⁻¹*x ∈ stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)) :
    let k := Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
    letI : NeZero k := ⟨(stabilizer_order_pos L (scalarFrobenius F L) n.factorial n lam hn).ne'⟩
    ∃ (a : ℕ) (ha : 0<a) (hkp : k.Coprime p) (hstable : Stable (scalarFrobenius F L) k c)
      (hrank : n=OrdinaryUniformTorusLabelR6.rank k a),
      linearRho h hb hJordan hGL F L n hn p psi lam=
        VirtualFiberProduct.pullbackIrr (linearRankEquiv F hrank)
          (linearRho h hb hJordan hGL F L (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
          (OrdinaryUniformTorusLabelR6.labels (scalarFrobenius F L) k c hstable a F p psi hkp ha)) ∧
      ∀ chi : Irr (Matrix.SpecialLinearGroup (Fin n) F),
        Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (linearRho h hb hJordan hGL F L n hn p psi lam) ↔
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
            (VirtualFiberProduct.pullbackIrr (linearSpecialRankEquiv F hrank).symm chi)
            (linearRho h hb hJordan hGL F L (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
          (OrdinaryUniformTorusLabelR6.labels (scalarFrobenius F L) k c hstable a F p psi hkp ha)) := by
  dsimp only
  letI : NeZero (Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))) :=
    ⟨(stabilizer_order_pos L (scalarFrobenius F L) n.factorial n lam hn).ne'⟩
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ := ActualScalarStaircaseClassificationR6.uniform_classification
    L (scalarFrobenius F L) n.factorial n lam hn hstairs c hc horbit
  have hr : n=OrdinaryUniformTorusLabelR6.rank (Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))) a := by
    simpa only [OrdinaryUniformTorusLabelR6.rank_eq] using hrank
  have hkp := stabilizer_order_coprime L (scalarFrobenius F L) n.factorial n lam hn p
  refine ⟨a,ha,hkp,hstable,hr,?_,?_⟩
  · exact linear_uniform_character h hb hJordan hGL F L p psi n hn _ c hkp a ha hstable hr lam hlabel
  · intro chi
    exact linear_uniform_constituent h hb hJordan hGL F L p psi n hn _ c hkp a ha hstable hr lam hlabel chi

theorem linear_unequal_classification (n : ℕ) (hn : 0<n)
    (lam : LinearScalarLabels F L n) (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (z c d : Lˣ) (hc : c ∈ support (weight L (scalarFrobenius F L) n.factorial n lam)) (hd : d ∈ support (weight L (scalarFrobenius F L) n.factorial n lam))
    (hne : c⁻¹*d ∉ stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
    (hgraph : ∀ x ∈ support (weight L (scalarFrobenius F L) n.factorial n lam), graphFixed (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)) z x) :
    let k := Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
    letI : NeZero k := ⟨(stabilizer_order_pos L (scalarFrobenius F L) n.factorial n lam hn).ne'⟩
    ∃ (c' : Lˣ) (a b : ℕ) (hbpos : 0<b) (hba : b<a) (hkp : (2*k).Coprime p) (hstable : Stable (scalarFrobenius F L) k c')
      (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b),
      linearRho h hb hJordan hGL F L n hn p psi lam=
        VirtualFiberProduct.pullbackIrr (linearRankEquiv F hrank)
          (linearRho h hb hJordan hGL F L (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos (lt_trans hbpos hba) hbpos) p psi
          (FiniteSourceTwoColourTorusR6.labels (scalarFrobenius F L) k c' hstable F p psi hkp a b (lt_trans hbpos hba) hbpos)) ∧
      ∀ chi : Irr (Matrix.SpecialLinearGroup (Fin n) F),
        Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (linearRho h hb hJordan hGL F L n hn p psi lam) ↔
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
            (VirtualFiberProduct.pullbackIrr (linearSpecialRankEquiv F hrank).symm chi)
            (linearRho h hb hJordan hGL F L (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos (lt_trans hbpos hba) hbpos) p psi
          (FiniteSourceTwoColourTorusR6.labels (scalarFrobenius F L) k c' hstable F p psi hkp a b (lt_trans hbpos hba) hbpos)) := by
  dsimp only
  letI : NeZero (Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))) :=
    ⟨(stabilizer_order_pos L (scalarFrobenius F L) n.factorial n lam hn).ne'⟩
  obtain ⟨c',a,b,hbpos,hba,hlabel,hstable,hrank⟩ := ActualScalarStaircaseClassificationR6.unequal_classification
    L (scalarFrobenius F L) n.factorial n lam hn hstairs z c d hc hd hne hgraph
  have hr : n=FiniteSourceTwoColourTorusR6.rank (Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))) a b := by
    simpa only [FiniteSourceTwoColourTorusR6.rank_eq] using hrank
  have hkp := ActualScalarUnequalGuardsR6.two_order_coprime
    L (scalarFrobenius F L) n.factorial n lam hn z c d hc hd hne hgraph p
  refine ⟨c',a,b,hbpos,hba,hkp,hstable,hr,?_,?_⟩
  · exact linear_unequal_character h hb hJordan hGL F L p psi n hn _ c' hkp a b (lt_trans hbpos hba) hbpos hstable hr lam hlabel
  · intro chi
    exact linear_unequal_constituent h hb hJordan hGL F L p psi n hn _ c' hkp a b (lt_trans hbpos hba) hbpos hstable hr lam hlabel chi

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

theorem unitary_uniform_classification (n : ℕ) (hn : 0<n)
    (lam : UnitaryScalarLabels F L n) (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (c : Lˣ) (hc : c ∈ support (weight L (inverseFrobenius F L) n.factorial n lam))
    (horbit : ∀ x ∈ support (weight L (inverseFrobenius F L) n.factorial n lam), c⁻¹*x ∈ stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)) :
    let k := Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
    letI : NeZero k := ⟨(stabilizer_order_pos L (inverseFrobenius F L) n.factorial n lam hn).ne'⟩
    ∃ (a : ℕ) (ha : 0<a) (hkp : k.Coprime p) (hstable : Stable (inverseFrobenius F L) k c)
      (hrank : n=OrdinaryUniformTorusLabelR6.rank k a),
      unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam=
        VirtualFiberProduct.pullbackIrr (unitaryRankEquiv F K hquad hrank)
          (unitaryRho h hb hJordan hGU F K L hquad e (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
          (OrdinaryUniformTorusLabelR6.labels (inverseFrobenius F L) k c hstable a F p psi hkp ha)) ∧
      ∀ chi : Irr (standardSU F K hquad n),
        Irr.LiesAbove (toGU F K hquad n) chi (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam) ↔
          Irr.LiesAbove (toGU F K hquad (OrdinaryUniformTorusLabelR6.rank k a))
            (VirtualFiberProduct.pullbackIrr (unitarySpecialRankEquiv F K hquad hrank).symm chi)
            (unitaryRho h hb hJordan hGU F K L hquad e (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
          (OrdinaryUniformTorusLabelR6.labels (inverseFrobenius F L) k c hstable a F p psi hkp ha)) := by
  dsimp only
  letI : NeZero (Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))) :=
    ⟨(stabilizer_order_pos L (inverseFrobenius F L) n.factorial n lam hn).ne'⟩
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ := ActualScalarStaircaseClassificationR6.uniform_classification
    L (inverseFrobenius F L) n.factorial n lam hn hstairs c hc horbit
  have hr : n=OrdinaryUniformTorusLabelR6.rank (Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))) a := by
    simpa only [OrdinaryUniformTorusLabelR6.rank_eq] using hrank
  have hkp := stabilizer_order_coprime L (inverseFrobenius F L) n.factorial n lam hn p
  refine ⟨a,ha,hkp,hstable,hr,?_,?_⟩
  · exact unitary_uniform_character h hb hJordan hGU F K L hquad e p psi n hn _ c hkp a ha hstable hr lam hlabel
  · intro chi
    exact unitary_uniform_constituent h hb hJordan hGU F K L hquad e p psi n hn _ c hkp a ha hstable hr lam hlabel chi

theorem unitary_unequal_classification (n : ℕ) (hn : 0<n)
    (lam : UnitaryScalarLabels F L n) (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (z c d : Lˣ) (hc : c ∈ support (weight L (inverseFrobenius F L) n.factorial n lam)) (hd : d ∈ support (weight L (inverseFrobenius F L) n.factorial n lam))
    (hne : c⁻¹*d ∉ stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
    (hgraph : ∀ x ∈ support (weight L (inverseFrobenius F L) n.factorial n lam), graphFixed (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)) z x) :
    let k := Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
    letI : NeZero k := ⟨(stabilizer_order_pos L (inverseFrobenius F L) n.factorial n lam hn).ne'⟩
    ∃ (c' : Lˣ) (a b : ℕ) (hbpos : 0<b) (hba : b<a) (hkp : (2*k).Coprime p) (hstable : Stable (inverseFrobenius F L) k c')
      (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b),
      unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam=
        VirtualFiberProduct.pullbackIrr (unitaryRankEquiv F K hquad hrank)
          (unitaryRho h hb hJordan hGU F K L hquad e (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos (lt_trans hbpos hba) hbpos) p psi
          (FiniteSourceTwoColourTorusR6.labels (inverseFrobenius F L) k c' hstable F p psi hkp a b (lt_trans hbpos hba) hbpos)) ∧
      ∀ chi : Irr (standardSU F K hquad n),
        Irr.LiesAbove (toGU F K hquad n) chi (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam) ↔
          Irr.LiesAbove (toGU F K hquad (FiniteSourceTwoColourTorusR6.rank k a b))
            (VirtualFiberProduct.pullbackIrr (unitarySpecialRankEquiv F K hquad hrank).symm chi)
            (unitaryRho h hb hJordan hGU F K L hquad e (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos (lt_trans hbpos hba) hbpos) p psi
          (FiniteSourceTwoColourTorusR6.labels (inverseFrobenius F L) k c' hstable F p psi hkp a b (lt_trans hbpos hba) hbpos)) := by
  dsimp only
  letI : NeZero (Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))) :=
    ⟨(stabilizer_order_pos L (inverseFrobenius F L) n.factorial n lam hn).ne'⟩
  obtain ⟨c',a,b,hbpos,hba,hlabel,hstable,hrank⟩ := ActualScalarStaircaseClassificationR6.unequal_classification
    L (inverseFrobenius F L) n.factorial n lam hn hstairs z c d hc hd hne hgraph
  have hr : n=FiniteSourceTwoColourTorusR6.rank (Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))) a b := by
    simpa only [FiniteSourceTwoColourTorusR6.rank_eq] using hrank
  have hkp := ActualScalarUnequalGuardsR6.two_order_coprime
    L (inverseFrobenius F L) n.factorial n lam hn z c d hc hd hne hgraph p
  refine ⟨c',a,b,hbpos,hba,hkp,hstable,hr,?_,?_⟩
  · exact unitary_unequal_character h hb hJordan hGU F K L hquad e p psi n hn _ c' hkp a b (lt_trans hbpos hba) hbpos hstable hr lam hlabel
  · intro chi
    exact unitary_unequal_constituent h hb hJordan hGU F K L hquad e p psi n hn _ c' hkp a b (lt_trans hbpos hba) hbpos hstable hr lam hlabel chi

end Unitary

end Feit.ActualScalarClassifiedCharactersR6
