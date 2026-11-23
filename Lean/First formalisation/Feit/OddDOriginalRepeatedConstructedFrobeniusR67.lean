import Feit.OddDOriginalRepeatedCanonicalFrobeniusR67
import Feit.OddDOriginalRepeatedQuotientFrobeniusR67

/-! Actual regular-component presentation with all three Frobenius
compatibilities deduced. The matrix map, quotient maps and original hfield,
hSO and hReg are literal accepted constructions on SAME original data.
Canonical radical/rational tensor and Spin/terminal rational-model bindings
remain explicit. This is a fixed original class; all-class transport and G6
pair-orbit conclusions remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedConstructedFrobeniusR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 OddDOriginalRepeatedProjectiveComponentR67
open OddDOriginalRepeatedRegularCentralizerR67 OddDOriginalRepeatedRegularComponentR67
open OddDOriginalRepeatedReductionFrobeniusR67 OddDOriginalRepeatedQuotientFrobeniusR67
open AllCharacteristicCayleyR2
universe u v
variable {K : Type u} [Field K] [IsAlgClosed K]
section Original
variable {s t : ℕ} (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (bits : ∀ i, Factor B i →* Multiplicative (ZMod 2))
variable (D : OrthogonalDeterminantDictionary (fun i => ↥(Factor B i)) (factorMatrix B) bits)
variable (h2 : (2 : K) ≠ 0) (hodd : ∀ i, Odd (lengths i))
variable (uSO : naturalSO J 0) (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = cayley (1 / 2 : K) (1 / 2 : K) uSO.val.val.val)
variable (A : AlgebraicComponentLanguage.{u,v} K) (P : CentralCoverLanguage A)
variable (Spin : Type u) [Group Spin]
variable (spinGeometry : A.Geometry Spin) (ambientSOGeometry : A.Geometry ↥(naturalSO J 0))
variable (adjointGeometry : A.Geometry (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (piSO : Spin →* naturalSO J 0) (uSpin : Spin)
variable (coverLaw : PublishedCentralCoverLaw A P)
variable (S : OriginalSpinInput lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin)
variable (alpha beta : Subgroup.center Spin →* Kˣ)
variable (hfaith : Function.Injective (terminalCentreMap alpha beta))
variable (eAdj : Spin ⧸ Subgroup.center Spin ≃* (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (hAdj : ∀ a : Spin, eAdj (QuotientGroup.mk' (Subgroup.center Spin) a) =
  ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (piSO a))

variable (R : RegularComponentLanguage A)
variable (unitGeometry : A.Geometry Kˣ)
variable (torusGeometry : A.Geometry (AlgebraicTorus K))
variable (spinTorusGeometry : A.Geometry (Spin × AlgebraicTorus K))
variable (regularAmbientGeometry : A.Geometry (RegularAmbient alpha beta))
variable (regularCentralizerGeometry : A.Geometry (RegularCentralizer alpha beta uSpin))
variable (targetGeometry : A.Geometry (ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO))
variable (connectedLaws : PublishedConnectedImageLaws A R)
variable (componentLaws : PublishedComponentLaws A)
variable (C : OriginalRegularGeometry lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj
  R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry)
variable (ambientGeometry : A.Geometry ↥(orthogonalCentralizer J X))
variable (factorGeometry : ∀ i, A.Geometry ↥(Factor B i))
variable (productGeometry : A.Geometry (∀ i, Factor B i))
variable (soGeometry : A.Geometry ↥(naturalSO J X))
variable (G : OriginalGeometricInput lengths J X B reduce A
  ambientGeometry factorGeometry productGeometry soGeometry)
variable (imageLaw : PublishedComponentImageLaw A)
variable (T : OriginalProjectiveGeometry lengths J X B reduce embed L bits D h2 hodd uSO hu hX A adjointGeometry soGeometry targetGeometry)

variable (sigma : K →+* K)
variable (FC : orthogonalCentralizer J X →* orthogonalCentralizer J X)
variable (U : RadicalLanguage A) (radicalLaws : PublishedRadicalLaws A U)
variable (M : OriginalRationalTensorInput lengths J X B reduce sigma FC A U ambientGeometry)
variable (FS : Spin →* Spin) (hFS : Function.Surjective FS)
variable (huSpin : FS uSpin = uSpin)
variable (hpi : ∀ a : Spin, (piSO (FS a)).val.val.val =
  ((piSO a).val.val.val).map sigma)
variable (FT : AlgebraicTorus K →* AlgebraicTorus K)
variable (hterminal : ∀ z, FT (terminalCentreMap alpha beta z) =
  terminalCentreMap alpha beta (centerFrobenius FS hFS z))

include hfaith hpi hterminal in
/-- SAME original component input, with the matrix covariance and both
quotient squares derived from the actual primitive rational-model data. -/
theorem original_constructed_frobenius_component_input :
    letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
    ∃ pc : Multiplicative (evenSigns s t) →*
      (RegularCentralizer alpha beta uSpin) ⧸ A.component regularCentralizerGeometry,
      OriginalComponentInput pc (OddDOriginalRepeatedFrobeniusR67.originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma (matrixFrobeniusSO J X sigma FC M.field_matrix) (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) (original_multiplicity_frobenius lengths J X B reduce embed L sigma FC A U ambientGeometry radicalLaws M) (original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi) (regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj))) := by
  exact OddDOriginalRepeatedCanonicalFrobeniusR67.original_canonical_frobenius_component_input lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta hfaith eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FC U radicalLaws M (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) (original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi) (regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj))

end Original
end Feit.OddDOriginalRepeatedConstructedFrobeniusR67
