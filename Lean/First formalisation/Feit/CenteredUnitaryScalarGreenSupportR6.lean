import Feit.CenteredUnitaryScalarPairR6
import Feit.CenteredScalarBlockExtensionR6
import Feit.FiniteDualGreenSupportProjectionR6
import Feit.FiniteDualGreenMatrixValuesR4
import Feit.DeterminantScalarTorusR5

/-! The original norm-one scalar times the actual signed-unitary centralizer
blocks has primary support only at its two actual scalar orbits. The original
quadratic coefficient embedding is retained, and the constructed standard
isometry preserves the same primary partitions. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe v
namespace Feit.CenteredUnitaryScalarGreenSupportR6
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarCentralizerR6
open CenteredUnitaryScalarPairR6 CenteredUnitaryScalarElementR5
open FiniteScalarFrobeniusOrbitsR3 CenteredStandardUnitaryGroupR3
open FiniteMatrixPrimaryOrbitsR3
open StandardUnitaryPrimaryDataNR3 StandardUnitaryPrimaryDataR3
open MultialphabetSupportProjectionR6 FiniteDualGreenCoordinatesR3
open FiniteDualSchurPolynomialsR3 FiniteGreenMatrixValuesR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

def forgetProduct : ProductFirst F K hquad lengths s₀ →*
    CenteredScalarCentralizerPairR6.ProductFirst K lengths s₀ where
  toFun u a := ⟨(u a).val, (u a).property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blockHom_forget (u : ProductFirst F K hquad lengths s₀) :
    (blockHom F K hquad lengths s₀ 1 zero_lt_one u).val =
      (CenteredScalarCentralizerPairR6.blockHom K lengths s₀
        (forgetProduct F K hquad lengths s₀ u)).val := rfl

variable (hp : ∀ s, 0 < lengths s)

def shifted (x : normOneUnits F K hquad) (u : ProductFirst F K hquad lengths s₀) :
    unitarySubgroup F K hquad lengths :=
  ⟨scalarHom F K hquad lengths s₀ x * (blockHom F K hquad lengths s₀ 1 zero_lt_one u).val,
    (unitarySubgroup F K hquad lengths).mul_mem
      (normOneScalarHom_mem F K hquad lengths hp (coordinates F K hquad s₀ x)).1
      (blockHom F K hquad lengths s₀ 1 zero_lt_one u).property.1⟩

theorem shifted_val_linear (x : normOneUnits F K hquad)
    (u : ProductFirst F K hquad lengths s₀) :
    (shifted F K hquad lengths s₀ hp x u).val =
      CenteredLinearScalarElementR5.scalarHom K lengths s₀ x.val *
        (CenteredScalarCentralizerPairR6.blockHom K lengths s₀
          (forgetProduct F K hquad lengths s₀ u)).val := by
  change scalarHom F K hquad lengths s₀ x * _ = _
  rw [scalarHom_eq_linear, blockHom_forget]

theorem shifted_eq_source (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1)
    (u : ProductFirst F K hquad lengths s₀) :
    shifted F K hquad lengths s₀ hp x u =
      CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad lengths
        (special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths
          (blockHom F K hquad lengths s₀ 1 zero_lt_one u)) := by
  apply Subtype.ext
  rfl

variable (L : Type v) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})

omit [Algebra.IsAlgebraic F L] in
theorem shifted_primaryPartition_off (x : normOneUnits F K hquad)
    (u : ProductFirst F K hquad lengths s₀) (a : L)
    (hax : a ≠ e (x.val : K)) (ha1 : a ≠ 1) :
    MatrixPrimaryPartitionR3.primaryPartition hJordan
      ((shifted F K hquad lengths s₀ hp x u).val.val.map e) a = ⊥ := by
  rw [shifted_val_linear]
  exact CenteredScalarBlockExtensionR6.shifted_primaryPartition_embedding_off
    K lengths s₀ L e.toRingHom hJordan x.val
    (forgetProduct F K hquad lengths s₀ u) a hax ha1

omit lengths s₀ hp hJordan in
def scalarOrbit (x : normOneUnits F K hquad) : unitaryOrbits F L :=
  Quotient.mk _ (Units.map e.toRingHom.toMonoidHom x.val)

omit lengths s₀ hp hJordan in
def scalarAlphabet (n : ℕ) (x : normOneUnits F K hquad) : Finset (UnitaryOrbits F L n) :=
  Finset.univ.filter (fun o => o.val = scalarOrbit F K hquad L e x ∨
    o.val = scalarOrbit F K hquad L e 1)

omit lengths s₀ hp hJordan in
theorem mem_scalarAlphabet (n : ℕ) (x : normOneUnits F K hquad) (o : UnitaryOrbits F L n) :
    o ∈ scalarAlphabet F K hquad L e n x ↔
      o.val = scalarOrbit F K hquad L e x ∨ o.val = scalarOrbit F K hquad L e 1 := by
  simp [scalarAlphabet]

theorem shifted_standardData_off (x : normOneUnits F K hquad)
    (u : ProductFirst F K hquad lengths s₀) (o : UnitaryOrbits F L (∑ s, lengths s))
    (ho : o ∉ scalarAlphabet F K hquad L e (∑ s, lengths s) x) :
    standardDataN F K L hquad e hJordan (∑ s, lengths s)
      (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u)) o = ⊥ := by
  have hne := mt (mem_scalarAlphabet F K hquad L e _ x o).mpr ho
  have hnx : o.val ≠ scalarOrbit F K hquad L e x := fun h => hne (Or.inl h)
  have hn1 : o.val ≠ scalarOrbit F K hquad L e 1 := fun h => hne (Or.inr h)
  let a : Lˣ := Quotient.out o.val
  have hq : Quotient.mk _ a = o.val := Quotient.out_eq o.val
  have hax : (a : L) ≠ e (x.val : K) := by
    intro he
    apply hnx
    exact hq.symm.trans (congrArg (Quotient.mk _)
      (show a = Units.map e.toRingHom.toMonoidHom x.val from Units.ext he))
  have ha1 : (a : L) ≠ 1 := by
    intro he
    apply hn1
    exact hq.symm.trans (congrArg (Quotient.mk _)
      (show a = Units.map e.toRingHom.toMonoidHom (1 : normOneUnits F K hquad).val
        from Units.ext (by simpa using he)))
  rw [standardDataN_value F K L hquad e hJordan _ _ o a hq,
    primaryPartition_standardUnitaryEquiv]
  exact shifted_primaryPartition_off F K hquad lengths s₀ hp L e hJordan x u a hax ha1

variable [IsAlgClosed L]

theorem shifted_standardIndex_supported (x : normOneUnits F K hquad)
    (u : ProductFirst F K hquad lengths s₀) :
    supportedPattern (unitaryDegree F L (n := ∑ s, lengths s)) (∑ s, lengths s)
      (scalarAlphabet F K hquad L e (∑ s, lengths s) x)
      (standardIndex F K L hquad e hJordan (∑ s, lengths s)
        (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u))).1 := by
  intro o ho
  change (standardDataN F K L hquad e hJordan (∑ s, lengths s)
    (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u)) o).card = 0
  rw [shifted_standardData_off F K hquad lengths s₀ hp L e hJordan x u o ho]
  rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem shifted_unitaryValue_projection
    (lam : FiniteTorusDualLabelsR3.UnitaryLabels F L (∑ s, lengths s))
    (x : normOneUnits F K hquad) (u : ProductFirst F K hquad lengths s₀) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan (∑ s, lengths s) lam
      (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u)) =
      (unitaryBasis h hb F L (∑ s, lengths s)).repr
        (keepVector ℂ (unitaryDegree F L (n := ∑ s, lengths s)) (∑ s, lengths s) (∑ s, lengths s)
          (scalarAlphabet F K hquad L e (∑ s, lengths s) x)
          (unitaryVector F L (∑ s, lengths s) lam))
        (standardIndex F K L hquad e hJordan (∑ s, lengths s)
          (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u))) :=
  FiniteDualGreenSupportProjectionR6.unitaryCoordinate_of_supported h hb F L _
    (scalarAlphabet F K hquad L e (∑ s, lengths s) x) lam _
    (shifted_standardIndex_supported F K hquad lengths s₀ hp L e hJordan x u)

end Feit.CenteredUnitaryScalarGreenSupportR6
