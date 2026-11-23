import Feit.OddDOriginalRepeatedRegularCentralizerR67

/-! The original repeated-part regular centralizer: actual component and signs.

K is the SAME algebraically closed base. The interpretation predicates refer
to reduced algebraic groups and their Zariski connected algebraic subgroups,
not a chosen topology on abstract groups or finite rational point groups.
MT2011 Example1.12(1), Proposition1.13(a) and Proposition1.10(c) provide the
connected Gm and product clauses. GM2020 Section1.1.3 provides connected
regular image. Their exact interpretation inhabitants remain explicit.

The actual external torus map has the derived first-module kernel. Its
connected image therefore supplies UC2 at the SAME regular-centralizer map.
Source Normal is derived from cached G3 target Normal. Literal quotient
equivalence and representative equations transport the existing sign map;
no component/kernel/onto/Normal outcome is an original premise.

Actual terminal-spin, adjoint, rank/partition/tensor and geometry bindings
remain explicit applicability. Frobenius/all-class and repeated Spin-pair
orbit work remains separate. There is no rational fixed-point onto claim,
no arbitrary SO-to-Reg homomorphic lift, and no source180-excluded component
outcome used as cited background. R57 exclusion/R58 replacement is retained.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedRegularComponentR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 OddDOriginalRepeatedProjectiveComponentR67
open OddDOriginalRepeatedRegularCentralizerR67 OddDOriginalDiagonalQuotientR57
open AllCharacteristicCayleyR2
universe u v
variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Precise geometric dictionary predicates over the algebraically closed base.
QuotientModel means the actual reduced algebraic quotient by the indicated
closed normal subgroup, with its geometric-point quotient identification. -/
structure RegularComponentLanguage (A : AlgebraicComponentLanguage.{u,v} K) where
  GmModel : A.Geometry Kˣ → Prop
  BinaryProductModel : {H P : Type u} → [Group H] → [Group P] →
    A.Geometry H → A.Geometry P → A.Geometry (H × P) → Prop
  QuotientModel : {H : Type u} → [Group H] → A.Geometry H →
    (N : Subgroup H) → [N.Normal] → A.Geometry (H ⧸ N) → Prop

/-- Uniform cited connectedness clauses; no original map or component outcome
occurs in them. Model inhabitants and actual regularity are separate inputs. -/
structure PublishedConnectedImageLaws (A : AlgebraicComponentLanguage.{u,v} K)
    (R : RegularComponentLanguage A) : Prop where
  gm_connected : ∀ g : A.Geometry Kˣ, R.GmModel g → A.Connected g ⊤
  product_connected : ∀ {H P : Type u} [Group H] [Group P]
    (h : A.Geometry H) (p : A.Geometry P) (t : A.Geometry (H × P)),
    R.BinaryProductModel h p t → A.Connected h ⊤ → A.Connected p ⊤ →
      A.Connected t ⊤
  image_connected : ∀ {H P : Type u} [Group H] [Group P]
    (h : A.Geometry H) (p : A.Geometry P) (f : H →* P),
    A.Regular h p f → A.Connected h ⊤ → A.Connected p f.range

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

/-- Every field binds the literal original object/map to its actual algebraic
interpretation. No connectedness of the desired kernel or component equality
is included. The product/quotient/source-model fields remain applicability
even when only their regular-map consequences enter the finite deduction. -/
structure OriginalRegularGeometry : Prop where
  gm_model : R.GmModel unitGeometry
  torus_product_model : R.BinaryProductModel unitGeometry unitGeometry torusGeometry
  ambient_product_model : R.BinaryProductModel spinGeometry torusGeometry spinTorusGeometry
  ambient_quotient_model : R.QuotientModel spinTorusGeometry
    (diagonalKernel (terminalCentreMap alpha beta)) regularAmbientGeometry
  centralizer_model : A.SubgroupModel regularAmbientGeometry (RegularCentralizer alpha beta uSpin) regularCentralizerGeometry
  torus_regular : A.Regular torusGeometry regularCentralizerGeometry (torusIntoCentralizer alpha beta uSpin)
  projection_regular : A.Regular regularCentralizerGeometry targetGeometry (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj)

variable (connectedLaws : PublishedConnectedImageLaws A R)
variable (componentLaws : PublishedComponentLaws A)
variable (C : OriginalRegularGeometry lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj
  R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry)

include connectedLaws C in
theorem original_regular_kernel_connected :
    A.Connected regularCentralizerGeometry (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj).ker := by
  have hunit := connectedLaws.gm_connected unitGeometry C.gm_model
  have htorus := connectedLaws.product_connected unitGeometry unitGeometry torusGeometry
    C.torus_product_model hunit hunit
  have himage := connectedLaws.image_connected torusGeometry regularCentralizerGeometry
    (torusIntoCentralizer alpha beta uSpin) C.torus_regular htorus
  exact (original_regular_centralizer_kernel lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj).symm ▸ himage

include coverLaw connectedLaws componentLaws C in
theorem original_regular_component_preimage :
    A.component regularCentralizerGeometry = (A.component targetGeometry).comap (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) := by
  exact componentLaws.connected_kernel_preimage regularCentralizerGeometry targetGeometry
    (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) C.projection_regular (original_regular_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj)
    (original_regular_kernel_connected lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws C)

variable (ambientGeometry : A.Geometry ↥(orthogonalCentralizer J X))
variable (factorGeometry : ∀ i, A.Geometry ↥(Factor B i))
variable (productGeometry : A.Geometry (∀ i, Factor B i))
variable (soGeometry : A.Geometry ↥(naturalSO J X))
variable (G : OriginalGeometricInput lengths J X B reduce A
  ambientGeometry factorGeometry productGeometry soGeometry)
variable (imageLaw : PublishedComponentImageLaw A)
variable (T : OriginalProjectiveGeometry lengths J X B reduce embed L bits D h2 hodd uSO hu hX A adjointGeometry soGeometry targetGeometry)

include coverLaw connectedLaws componentLaws C G imageLaw T in
theorem original_regular_component_normal : (A.component regularCentralizerGeometry).Normal := by
  have hpre := original_regular_component_preimage lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C
  have hn := Subgroup.Normal.comap (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T) (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj)
  exact hpre.symm ▸ hn

/-- Literal quotient of the original regular centralizer by its actual identity
component; both Normal instances are the named deductions at the SAME data. -/
def originalRegularComponentEquiv :
    letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
    letI : (A.component regularCentralizerGeometry).Normal := (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T)
    ((RegularCentralizer alpha beta uSpin) ⧸ A.component regularCentralizerGeometry) ≃*
      ((ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) ⧸ A.component targetGeometry) := by
  letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
  letI : (A.component regularCentralizerGeometry).Normal := (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T)
  let f := (QuotientGroup.mk' (A.component targetGeometry)).comp (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj)
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp (original_regular_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj)
  have hk : A.component regularCentralizerGeometry = f.ker := by
    calc
      A.component regularCentralizerGeometry = (A.component targetGeometry).comap (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) :=
        original_regular_component_preimage lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C
      _ = f.ker := by
        ext x
        change (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) x ∈ A.component targetGeometry ↔
          QuotientGroup.mk' (A.component targetGeometry) ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) x) = 1
        exact (QuotientGroup.eq_one_iff ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) x)).symm
  exact (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

theorem originalRegularComponentEquiv_apply (r : RegularCentralizer alpha beta uSpin) :
    letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
    letI : (A.component regularCentralizerGeometry).Normal := (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T)
    (originalRegularComponentEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) (QuotientGroup.mk' (A.component regularCentralizerGeometry) r) =
      QuotientGroup.mk' (A.component targetGeometry) ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) r) := rfl

include hfaith in
/-- The original regular component receives the SAME even-sign presentation.
The naturalSO/regular representative compatibility is a universally quantified
same-image conclusion, not a supplied original outcome or homomorphic lift. -/
theorem original_regular_component_sign_presentation :
    letI : (A.component regularCentralizerGeometry).Normal := (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T)
    ∃ pc : Multiplicative (evenSigns s t) →*
        ((RegularCentralizer alpha beta uSpin) ⧸ A.component regularCentralizerGeometry),
      Function.Surjective pc ∧
      (∀ v : evenSigns s t, pc (Multiplicative.ofAdd v) = 1 ↔ v = 0 ∨ v = centralSign s t) ∧
      ∀ (x : naturalSO J X) (r : RegularCentralizer alpha beta uSpin), (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) r = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x →
        pc ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) x) = QuotientGroup.mk' (A.component regularCentralizerGeometry) r := by
  letI : (A.component targetGeometry).Normal := (original_projective_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T)
  letI : (A.component regularCentralizerGeometry).Normal := (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T)
  obtain ⟨pcT,honto,hkernel,hrep⟩ := original_projective_component_sign_presentation lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S ambientGeometry factorGeometry productGeometry soGeometry componentLaws G targetGeometry imageLaw T
  let e := originalRegularComponentEquiv lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
  let pc := e.symm.toMonoidHom.comp pcT
  refine ⟨pc,e.symm.surjective.comp honto,?_,?_⟩
  · intro v
    have he : e.symm (pcT (Multiplicative.ofAdd v)) = 1 ↔ pcT (Multiplicative.ofAdd v) = 1 :=
      e.symm.map_eq_one_iff
    exact he.trans (hkernel v)
  · intro x r hr
    apply e.injective
    change e (e.symm (pcT ((naturalSigns lengths J X B reduce embed L bits D h2 hodd) x))) =
      e (QuotientGroup.mk' (A.component regularCentralizerGeometry) r)
    exact (e.apply_symm_apply _).trans ((hrep x).trans
      ((congrArg (QuotientGroup.mk' (A.component targetGeometry)) hr.symm).trans
        (originalRegularComponentEquiv_apply lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T r).symm))
end Original
end Feit.OddDOriginalRepeatedRegularComponentR67
