import Feit.FiniteDualGreenDomainR6
import Feit.FullGreenFormulaCharactersR4
import Feit.OrdinaryCharacterAction
import Feit.StandardGeneralUnitaryAutomorphismsR3

/-! Actual standard-GU domain covariance, retaining the same embedding e.
The coefficient map uses its literal embedding square, while inverse
transpose uses the original matrix inverse and transpose kernels. The GU
global sign is already retained by the proved Fourier--Schur covariance. -/

noncomputable section
open scoped Classical
namespace Feit.FullGreenUnitaryDomainR6
open FiniteTorusDomainActionR6 FiniteDualGreenDomainR6 MatrixPrimaryDomainR6
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open StandardUnitaryPrimaryDataNR3 CenteredStandardUnitaryGroupR3
open MatrixPrimaryPartitionR3 FinitePrimaryBasisIndicesR3 FiniteGreenMatrixValuesR3
open MatrixGraphFrobeniusR3 StandardGeneralUnitaryAutomorphismsR3
open NilpotentJordanBasisInputR3 FiniteTorusDualLabelsR3
open FullGreenFormulaCharactersR4 FullGreenCharacterFormulaInputR4

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{0,0})

theorem units_commute_inverseFrobenius (σ : L ≃+* L) :
    Commute (inverseFrobenius F L) (Units.mapEquiv σ.toMulEquiv) := by
  ext x
  change ((inverseFrobenius F L) (Units.mapEquiv σ.toMulEquiv x) : L) =
    σ ((inverseFrobenius F L x : Lˣ) : L)
  rw [inverseFrobenius_val, inverseFrobenius_val, map_inv₀, map_pow]
  rfl

theorem inverse_commute_inverseFrobenius :
    Commute (inverseFrobenius F L) (MulEquiv.inv Lˣ) := by
  apply MulEquiv.ext
  intro x
  exact map_inv (inverseFrobenius F L) x

theorem standardData_coefficients (n : ℕ) (τ : K ≃+* K) (σ : L ≃+* L)
    (hs : ∀ x, σ (e x) = e (τ x)) (g : standardGU F K hquad n)
    (o : UnitaryOrbits F L n) :
    standardDataN F K L hquad e hJordan n (coefficientAutomorphism F K hquad n τ g)
      (scalarEquiv (inverseFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
        (units_commute_inverseFrobenius F L σ) n o) =
      standardDataN F K L hquad e hJordan n g o := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep o.val
  rw [standardDataN_value F K L hquad e hJordan n g o x hx]
  rw [standardDataN_value F K L hquad e hJordan n _ _ (Units.mapEquiv σ.toMulEquiv x) (by
    change Quotient.mk _ _ = PermutationSquareOrbitEquivR6.orbitMap _ _
      (commute_equiv (inverseFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
        (units_commute_inverseFrobenius F L σ)) o.val
    rw [← hx]
    rfl)]
  have hm : (coefficientAutomorphism F K hquad n τ g).val.val.map e =
      (g.val.val.map e).map σ := by
    ext i j
    exact (hs (g.val.val i j)).symm
  rw [hm]
  exact primaryPartition_coefficients hJordan σ _ x

theorem standardData_graph (n : ℕ) (g : standardGU F K hquad n)
    (o : UnitaryOrbits F L n) :
    standardDataN F K L hquad e hJordan n (graph F K hquad n g)
      (scalarEquiv (inverseFrobenius F L) (MulEquiv.inv Lˣ)
        (inverse_commute_inverseFrobenius F L) n o) =
      standardDataN F K L hquad e hJordan n g o := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep o.val
  rw [standardDataN_value F K L hquad e hJordan n g o x hx]
  rw [standardDataN_value F K L hquad e hJordan n _ _ x⁻¹ (by
    change Quotient.mk _ _ = PermutationSquareOrbitEquivR6.orbitMap _ _
      (commute_equiv (inverseFrobenius F L) (MulEquiv.inv Lˣ)
        (inverse_commute_inverseFrobenius F L)) o.val
    rw [← hx]
    rfl), graph_val]
  change primaryPartition hJordan (g.val.inv.transpose.map e) (x⁻¹ : Lˣ) = _
  change primaryPartition hJordan (g.val.inv.map e).transpose _ = _
  rw [primaryPartition_transpose]
  exact primaryPartition_inverse hJordan
    (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g.val) x

theorem standardIndex_coefficients (n : ℕ) (τ : K ≃+* K) (σ : L ≃+* L)
    (hs : ∀ x, σ (e x) = e (τ x)) (g : standardGU F K hquad n) :
    standardIndex F K L hquad e hJordan n (coefficientAutomorphism F K hquad n τ g) =
      MultialphabetPermutationR6.indexMap (unitaryDegree F L) n n
        (scalarEquiv (inverseFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
          (units_commute_inverseFrobenius F L σ) n) (unitaryDegree_domain F L _ _ _)
        (standardIndex F K L hquad e hJordan n g) := by
  apply MultialphabetIndexRestrictionR6.labels_injective
  funext o
  obtain ⟨o,rfl⟩ := (scalarEquiv (inverseFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
    (units_commute_inverseFrobenius F L σ) n).surjective o
  rw [MultialphabetPermutationR6.indexMap_labels]
  change FinitePrimaryBasisIndicesR3.labels _ _ _ _ = FinitePrimaryBasisIndicesR3.labels _ _ _ _
  rw [labels_standardIndex, labels_standardIndex]
  exact standardData_coefficients F K L hquad e hJordan n τ σ hs g o

theorem standardIndex_graph (n : ℕ) (g : standardGU F K hquad n) :
    standardIndex F K L hquad e hJordan n (graph F K hquad n g) =
      MultialphabetPermutationR6.indexMap (unitaryDegree F L) n n
        (scalarEquiv (inverseFrobenius F L) (MulEquiv.inv Lˣ)
          (inverse_commute_inverseFrobenius F L) n) (unitaryDegree_domain F L _ _ _)
        (standardIndex F K L hquad e hJordan n g) := by
  apply MultialphabetIndexRestrictionR6.labels_injective
  funext o
  obtain ⟨o,rfl⟩ := (scalarEquiv (inverseFrobenius F L) (MulEquiv.inv Lˣ)
    (inverse_commute_inverseFrobenius F L) n).surjective o
  rw [MultialphabetPermutationR6.indexMap_labels]
  change FinitePrimaryBasisIndicesR3.labels _ _ _ _ = FinitePrimaryBasisIndicesR3.labels _ _ _ _
  rw [labels_standardIndex, labels_standardIndex]
  exact standardData_graph F K L hquad e hJordan n g o

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem unitaryValue_coefficients (n : ℕ) (τ : K ≃+* K) (σ : L ≃+* L)
    (hs : ∀ x, σ (e x) = e (τ x)) (lam : UnitaryLabels F L n)
    (g : standardGU F K hquad n) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n
      (unitaryLabels F L (Units.mapEquiv σ.toMulEquiv)
        (units_commute_inverseFrobenius F L σ) n lam) (coefficientAutomorphism F K hquad n τ g) =
      FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g := by
  unfold FiniteDualGreenMatrixValuesR4.unitaryValue
  rw [standardIndex_coefficients F K L hquad e hJordan n τ σ hs g]
  exact unitaryCoordinate_domain F L _ h hb _ _ lam _

theorem unitaryValue_graph (n : ℕ) (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n
      (unitaryLabels F L (MulEquiv.inv Lˣ) (inverse_commute_inverseFrobenius F L) n lam)
      (graph F K hquad n g) =
      FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g := by
  unfold FiniteDualGreenMatrixValuesR4.unitaryValue
  rw [standardIndex_graph F K L hquad e hJordan n g]
  exact unitaryCoordinate_domain F L _ h hb _ _ lam _

variable (hGU : UnitaryCharacterFormulaInput h hb hJordan) (n : ℕ) (hn : 0 < n)

theorem unitaryCharacter_coefficients (τ : K ≃+* K) (σ : L ≃+* L)
    (hs : ∀ x, σ (e x) = e (τ x)) (lam : UnitaryLabels F L n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn
      (unitaryLabels F L (Units.mapEquiv σ.toMulEquiv) (units_commute_inverseFrobenius F L σ) n lam) =
      Irr.automorphism (coefficientAutomorphism F K hquad n τ)
        (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam) := by
  apply Irr.ext
  intro g
  rw [Irr.automorphism_apply, unitaryCharacter_apply, unitaryCharacter_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    unitaryValue_coefficients F K L hquad e hJordan h hb n τ σ hs lam
      ((coefficientAutomorphism F K hquad n τ).symm g)

theorem unitaryCharacter_graph (lam : UnitaryLabels F L n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn
      (unitaryLabels F L (MulEquiv.inv Lˣ) (inverse_commute_inverseFrobenius F L) n lam) =
      Irr.automorphism (graph F K hquad n) (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam) := by
  apply Irr.ext
  intro g
  rw [Irr.automorphism_apply, unitaryCharacter_apply, unitaryCharacter_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    unitaryValue_graph F K L hquad e hJordan h hb n lam ((graph F K hquad n).symm g)

end Feit.FullGreenUnitaryDomainR6
