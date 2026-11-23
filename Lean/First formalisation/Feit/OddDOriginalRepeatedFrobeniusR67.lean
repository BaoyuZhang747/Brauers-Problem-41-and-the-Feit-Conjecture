import Feit.OddDOriginalRepeatedRegularComponentR67

/-! Frobenius on the SAME original repeated-part regular component quotient.

The primitive data are actual coefficient covariance on the designated
multiplicity matrices and two point-level natural/adjoint/regular Frobenius
squares. Their original rational-basis and geometric Frobenius identification
remain explicit applicability; no original component-fixedness, preservation,
pc, count or Taylor total is supplied as an input or relabelled a cited theorem.

Cached determinant signs imply target component preservation through G3's
actual image, then regular component preservation through G4's actual preimage.
The induced quotient endomorphism fixes the SAME constructed sign map by
individual geometric representatives. No SO-to-Reg homomorphic lift or
rational fixed-point surjectivity is asserted. Every rational-class application
still requires its actual original data; a basepoint alone is not all classes.
G6 Spin-pair orbits and all inherited model/source qualifications remain open.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedFrobeniusR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 OddDOriginalRepeatedProjectiveComponentR67
open OddDOriginalRepeatedRegularCentralizerR67 OddDOriginalRepeatedRegularComponentR67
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
variable (FSO : naturalSO J X →* naturalSO J X)
variable (FAdj : ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO →*
  ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO)
variable (FReg : RegularCentralizer alpha beta uSpin →* RegularCentralizer alpha beta uSpin)
variable (hfield : ∀ (x : naturalSO J X) i,
  (factorMatrix B i (reduce (FSO x).val i)).val =
    ((factorMatrix B i (reduce x.val i)).val).map sigma)
variable (hSO : ∀ x : naturalSO J X,
  FAdj ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) (FSO x))
variable (hReg : ∀ r : RegularCentralizer alpha beta uSpin,
  FAdj ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) r) = (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) (FReg r))

include hfield in
/-- Actual multiplicity-matrix covariance fixes the literal natural signs. -/
theorem original_natural_signs_frobenius (x : naturalSO J X) :
    (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (FSO x) = (naturalSigns lengths J X B reduce embed L bits D h2 hodd) x := by
  have he := determinantSigns_field (fun i => ↥(Factor B i)) (factorMatrix B)
    bits (reduce.comp (naturalSO J X).subtype) D h2 FSO sigma hfield x
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact congrArg Multiplicative.toAdd he

include coverLaw S componentLaws G imageLaw T hfield hSO in
/-- Component preservation is derived from the SAME natural sign kernel image. -/
theorem original_projective_component_frobenius_stable :
    A.component targetGeometry ≤ (A.component targetGeometry).comap FAdj := by
  have hc := original_projective_component_eq_image lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T
  intro a ha
  rw [hc] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  change FAdj ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) ∈ A.component targetGeometry
  rw [hSO, hc]
  refine ⟨FSO x, ?_, rfl⟩
  change (naturalSigns lengths J X B reduce embed L bits D h2 hodd) (FSO x) = 1
  rw [original_natural_signs_frobenius lengths J X B reduce embed L bits D h2 hodd sigma FSO hfield x]
  exact hx

include coverLaw connectedLaws componentLaws C G imageLaw T hfield hSO hReg in
/-- The actual regular component is preserved through the cached UC2 preimage. -/
theorem original_regular_component_frobenius_stable :
    A.component regularCentralizerGeometry ≤
      (A.component regularCentralizerGeometry).comap FReg := by
  have hp := original_regular_component_preimage lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C
  have ht := original_projective_component_frobenius_stable lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S targetGeometry componentLaws ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj hfield hSO
  intro r hr
  change FReg r ∈ A.component regularCentralizerGeometry
  rw [hp] at hr ⊢
  change (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) (FReg r) ∈ A.component targetGeometry
  rw [← hReg]
  exact ht hr

/-- Induced endomorphism of the literal original geometric-component quotient. -/
def originalRegularComponentFrobenius :
    letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
    (RegularCentralizer alpha beta uSpin) ⧸ A.component regularCentralizerGeometry →*
      (RegularCentralizer alpha beta uSpin) ⧸ A.component regularCentralizerGeometry := by
  letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
  exact QuotientGroup.map _ _ FReg (original_regular_component_frobenius_stable lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg)

/-- The induced endomorphism acts on the SAME original representative. -/
theorem originalRegularComponentFrobenius_apply (r : RegularCentralizer alpha beta uSpin) :
    letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
    (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) (QuotientGroup.mk' (A.component regularCentralizerGeometry) r) =
      QuotientGroup.mk' (A.component regularCentralizerGeometry) (FReg r) := by
  rfl

include hfaith hfield hSO hReg in
/-- Construct the complete component input at the SAME original quotient.
Actual Frobenius/basis identification and all-class family bindings remain
explicit; no desired component input is an original premise. -/
theorem original_regular_frobenius_component_input :
    letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
    ∃ pc : Multiplicative (evenSigns s t) →*
      (RegularCentralizer alpha beta uSpin) ⧸ A.component regularCentralizerGeometry,
      OriginalComponentInput pc (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) := by
  letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
  obtain ⟨pc, honto, hkernel, hrep⟩ :=
    original_regular_component_sign_presentation lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta hfaith eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
  refine ⟨pc, ⟨honto, hkernel, ?_⟩⟩
  intro v
  obtain ⟨x, hx⟩ := original_natural_signs_surjective lengths J X B reduce embed L bits D h2 hodd v
  obtain ⟨r, hr⟩ := (original_regular_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj) ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x)
  have hrepF := hrep (FSO x) (FReg r) (calc
    (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) (FReg r) = FAdj ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) r) := (hReg r).symm
    _ = FAdj ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) := congrArg FAdj hr
    _ = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) (FSO x) := hSO x)
  calc
    (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) (pc v) = (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) (pc ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) x)) :=
      congrArg (fun z => (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) (pc z)) hx.symm
    _ = (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) (QuotientGroup.mk' (A.component regularCentralizerGeometry) r) :=
      congrArg (originalRegularComponentFrobenius lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg) (hrep x r hr)
    _ = QuotientGroup.mk' (A.component regularCentralizerGeometry) (FReg r) :=
      originalRegularComponentFrobenius_apply lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FSO FAdj FReg hfield hSO hReg r
    _ = pc ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) (FSO x)) := hrepF.symm
    _ = pc ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) x) :=
      congrArg pc (original_natural_signs_frobenius lengths J X B reduce embed L bits D h2 hodd sigma FSO hfield x)
    _ = pc v := congrArg pc hx
end Original
end Feit.OddDOriginalRepeatedFrobeniusR67
