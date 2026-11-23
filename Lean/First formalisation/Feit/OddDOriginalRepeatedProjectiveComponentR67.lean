import Feit.OddDOriginalRepeatedProjectiveCentralizerR67

/-! The actual projective centralizer component and its determinant signs.

This consumes the SAME constructed projective centralizer map. A uniform
geometric component-image law UC1, reviewed from MT Proposition1.13 and GM
Section1.1.3, combines with the retained original SO component deduction.
The finite scalar quotient is handled through its actual surjection and kernel;
the connected-kernel preimage law is never used across {I,-I}.

Normality of the actual target identity component is derived, not assumed.
The literal geometric-component quotient is identified with the retained
scalar-first double quotient, including its representative equation. The
existing sign projection then supplies the original map, onto and kernel
deductions. No desired original component/kernel/onto outcome is a premise.

Actual algebraic interpretations, LS tensor and Spin/adjoint scalar-centre
applicability, and the stated morphism regularity remain explicit inputs.
Regular central torus comparison, Frobenius/all-class transport and repeated
Spin-pair orbit deductions remain separate. No general theory is rebuilt.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedProjectiveComponentR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 AllCharacteristicCayleyR2
universe u v

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Uniform geometric component-image law for an onto algebraic morphism.
No connected-kernel assumption is made or used in this direction. -/
structure PublishedComponentImageLaw (A : AlgebraicComponentLanguage.{u,v} K) : Prop where
  component_image : ∀ {H P : Type u} [Group H] [Group P]
    (h : A.Geometry H) (p : A.Geometry P) (f : H →* P),
    A.Regular h p f → Function.Surjective f →
    (A.component h).map f = A.component p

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

/-- The already-proved subgroup equality gives an actual same-matrix inverse. -/
theorem naturalToSpecial_surjective : Function.Surjective (naturalToSpecial lengths J X B reduce embed L bits D h2 hodd) := by
  intro c
  have hc : c.val ∈ naturalSO J X := by
    rw [natural_SO_eq_sign_special lengths J X B reduce embed L bits D h2 hodd]
    exact c.property
  refine ⟨⟨c.val, hc⟩, ?_⟩
  apply Subtype.ext
  rfl

theorem original_natural_signs_surjective : Function.Surjective (naturalSigns lengths J X B reduce embed L bits D h2 hodd) := by
  have hspecial := specialSigns_surjective (fun i => ↥(Factor B i)) (factorMatrix B)
    bits reduce D reduce.ker ⟨reduction_surjective lengths J X B reduce embed L, rfl⟩
  exact hspecial.comp (naturalToSpecial_surjective lengths J X B reduce embed L bits D h2 hodd)

theorem original_natural_scalar_sign : (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) =
    Multiplicative.ofAdd (centralSign s t) := by
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact negativeIdentity_sign_vector lengths J X B reduce embed L bits D h2

variable (uSO : naturalSO J 0) (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = cayley (1 / 2 : K) (1 / 2 : K) uSO.val.val.val)
variable (A : AlgebraicComponentLanguage.{u,v} K) (P : CentralCoverLanguage A)
variable (Spin : Type u) [Group Spin]
variable (spinGeometry : A.Geometry Spin) (ambientSOGeometry : A.Geometry ↥(naturalSO J 0))
variable (adjointGeometry : A.Geometry (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (piSO : Spin →* naturalSO J 0) (uSpin : Spin)
variable (coverLaw : PublishedCentralCoverLaw A P)
variable (S : OriginalSpinInput lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry
  adjointGeometry piSO uSpin)

/-- The actual scalar quotient is the actual projective centralizer. Both
kernel and onto facts are the retained G2 deductions at the SAME original data. -/
def originalScalarQuotientEquiv : (naturalSO J X) ⧸ (scalarKernel (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))) ≃* (ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) :=
  (QuotientGroup.quotientMulEquivOfEq
    (projectiveCentralizerMap_kernel J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX)
      (original_projective_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S))

theorem originalScalarQuotientEquiv_apply (x : naturalSO J X) :
    (originalScalarQuotientEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S) (QuotientGroup.mk' (scalarKernel (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))) x) = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x := rfl

variable (ambientGeometry : A.Geometry ↥(orthogonalCentralizer J X))
variable (factorGeometry : ∀ i, A.Geometry ↥(Factor B i))
variable (productGeometry : A.Geometry (∀ i, Factor B i))
variable (soGeometry : A.Geometry ↥(naturalSO J X))
variable (componentLaws : PublishedComponentLaws A)
variable (G : OriginalGeometricInput lengths J X B reduce A
  ambientGeometry factorGeometry productGeometry soGeometry)
variable (targetGeometry : A.Geometry (ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO))
variable (imageLaw : PublishedComponentImageLaw A)

/-- Exact target centralizer geometry and regularity of the already-constructed
original quotient restriction. No target component or normality is supplied. -/
structure OriginalProjectiveGeometry : Prop where
  centralizer_model : A.SubgroupModel adjointGeometry (ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) targetGeometry
  restriction_regular : A.Regular soGeometry targetGeometry (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX)

variable (T : OriginalProjectiveGeometry lengths J X B reduce embed L bits D h2 hodd uSO hu hX A adjointGeometry soGeometry targetGeometry)

include coverLaw S componentLaws G imageLaw T in
theorem original_projective_component_eq_image :
    A.component targetGeometry = (naturalSigns lengths J X B reduce embed L bits D h2 hodd).ker.map (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) := by
  rw [← imageLaw.component_image soGeometry targetGeometry (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) T.restriction_regular
    (original_projective_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S)]
  rw [← original_natural_sign_kernel lengths J X B reduce embed L bits D h2 hodd A ambientGeometry factorGeometry productGeometry soGeometry componentLaws G]

include coverLaw S componentLaws G imageLaw T in
theorem original_projective_component_normal : (A.component targetGeometry).Normal := by
  rw [original_projective_component_eq_image lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T]
  exact Subgroup.Normal.map inferInstance (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX)
    (original_projective_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S)

include coverLaw S componentLaws G imageLaw T in
theorem original_scalar_component_image :
    ((naturalSigns lengths J X B reduce embed L bits D h2 hodd).ker.map (QuotientGroup.mk' (scalarKernel (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))))).map (originalScalarQuotientEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S).toMonoidHom =
      A.component targetGeometry := by
  rw [Subgroup.map_map]
  have he : (originalScalarQuotientEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S).toMonoidHom.comp (QuotientGroup.mk' (scalarKernel (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))) = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) := by
    apply MonoidHom.ext
    intro x
    exact originalScalarQuotientEquiv_apply lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S x
  rw [he]
  exact (original_projective_component_eq_image lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T).symm

/-- The target is literally the geometric identity-component quotient.
Its Normal proof is the preceding deduction, exposed as an auditable let. -/
def originalProjectiveComponentEquiv :
    letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
    CentralComponentQuotient (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) ≃* ((ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) ⧸ A.component targetGeometry) := by
  letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
  exact QuotientGroup.congr _ _ (originalScalarQuotientEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S) (original_scalar_component_image lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)

theorem originalProjectiveComponentEquiv_apply (x : naturalSO J X) :
    letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
    (originalProjectiveComponentEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T) (componentProjection (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) x) =
      QuotientGroup.mk' (A.component targetGeometry) ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) := by
  letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
  change QuotientGroup.mk' (A.component targetGeometry)
    ((originalScalarQuotientEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S) (QuotientGroup.mk' (scalarKernel (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))) x)) = _
  exact congrArg (QuotientGroup.mk' (A.component targetGeometry))
    (originalScalarQuotientEquiv_apply lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S x)

/-- Construct the required sign presentation of this actual geometric component
group by transporting the retained finite sign proof, without a supplied pc. -/
theorem original_projective_component_sign_presentation :
    letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
    ∃ pc : Multiplicative (evenSigns s t) →* ((ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) ⧸ A.component targetGeometry),
      Function.Surjective pc ∧
      (∀ v : evenSigns s t, pc (Multiplicative.ofAdd v) = 1 ↔ v = 0 ∨ v = centralSign s t) ∧
      ∀ x : naturalSO J X, pc ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) x) =
        QuotientGroup.mk' (A.component targetGeometry) ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) := by
  letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
  let e := (originalProjectiveComponentEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
  let hd := original_natural_signs_surjective lengths J X B reduce embed L bits D h2 hodd
  let sp := signProjection (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) hd
  let pc := e.toMonoidHom.comp sp
  refine ⟨pc, e.surjective.comp (signProjection_surjective (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) hd), ?_, ?_⟩
  · intro v
    have he : e (sp (Multiplicative.ofAdd v)) = 1 ↔ sp (Multiplicative.ofAdd v) = 1 :=
      e.map_eq_one_iff
    exact he.trans (signProjection_kernel (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) hd
      (original_natural_scalar_sign lengths J X B reduce embed L bits D h2 hodd) v)
  · intro x
    change e (sp ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) x)) = _
    exact (congrArg e (signProjection_apply_delta (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) hd x)).trans
      (originalProjectiveComponentEquiv_apply lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T x)
end Original
end Feit.OddDOriginalRepeatedProjectiveComponentR67
