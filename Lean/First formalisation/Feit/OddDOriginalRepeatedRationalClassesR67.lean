import Feit.OddDOriginalRepeatedConstructedFrobeniusR67
import Mathlib.Tactic.Group

/-! Original repeated-part components at every F-fixed geometric conjugate.
The centralizer conjugation, Lang difference, component transport and its
Frobenius square are constructed on the SAME regular group. The final caller
obtains its base input from the accepted original construction. Actual
algebraic centralizer interpretations and regularity of the exact conjugation
remain precise structural inputs. Finite Taylor-class embedding and G6 remain
separate; no general algebraic-group theory or accepted parent is reproved. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.OddDOriginalRepeatedRationalClassesR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 OddDOriginalRepeatedProjectiveComponentR67
open OddDOriginalRepeatedRegularCentralizerR67 OddDOriginalRepeatedRegularComponentR67
open OddDOriginalRepeatedReductionFrobeniusR67 OddDOriginalRepeatedQuotientFrobeniusR67
open OddDOriginalDiagonalQuotientR57 OddDOriginalBoundaryCoordinatesR57
open AllCharacteristicCayleyR2
universe u v
variable {K : Type u} [Field K] [IsAlgClosed K]

section Centralizers
variable {H : Type u} [Group H]

abbrev Centralizer (a : H) := Subgroup.centralizer ({a} : Set H)

/-- Literal F-fixed points in the original geometric conjugacy class. -/
def RationalConjugate (F : H →* H) (a : H) := {b : H // F b = b ∧ IsConj a b}

def chosenConjugator (F : H →* H) (a : H) (c : RationalConjugate F a) : H :=
  Classical.choose (isConj_iff.mp c.property.2)

theorem chosenConjugator_spec (F : H →* H) (a : H) (c : RationalConjugate F a) :
    chosenConjugator F a c * a * (chosenConjugator F a c)⁻¹ = c.val :=
  Classical.choose_spec (isConj_iff.mp c.property.2)

def centralizerConjugation (a b g : H) (hg : g*a*g⁻¹=b) :
    Centralizer a ≃* Centralizer b where
  toFun x := ⟨g*x.val*g⁻¹, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← hg]
    simpa only [conj_mul] using congrArg (fun y : H => g*y*g⁻¹)
      (Subgroup.mem_centralizer_singleton_iff.mp x.property)⟩
  invFun y := ⟨g⁻¹*y.val*g, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hy := Subgroup.mem_centralizer_singleton_iff.mp y.property
    have hy' : y.val*(g*a*g⁻¹)=(g*a*g⁻¹)*y.val := by
      calc
        _ = y.val*b := congrArg (fun z : H => y.val*z) hg
        _ = b*y.val := hy
        _ = _ := congrArg (fun z : H => z*y.val) hg.symm
    simpa [mul_assoc] using congrArg (fun z : H => g⁻¹*z*g) hy' ⟩
  left_inv x := by apply Subtype.ext; simp [mul_assoc]
  right_inv y := by apply Subtype.ext; simp [mul_assoc]
  map_mul' x y := by apply Subtype.ext; exact conj_mul.symm

def rationalCentralizerTransport (F : H →* H) (a : H) (c : RationalConjugate F a) :
    Centralizer a ≃* Centralizer c.val :=
  centralizerConjugation a c.val (chosenConjugator F a c) (chosenConjugator_spec F a c)

theorem rationalCentralizerTransport_apply (F : H →* H) (a : H)
    (c : RationalConjugate F a) (x : Centralizer a) :
    (rationalCentralizerTransport F a c x).val =
      chosenConjugator F a c * x.val * (chosenConjugator F a c)⁻¹ := rfl

/-- The Lang difference belongs to the original centralizer by rationality of both points. -/
def rationalTwist (F : H →* H) (a : H) (ha : F a=a) (c : RationalConjugate F a) :
    Centralizer a := by
  let g := chosenConjugator F a c
  have hg : g*a*g⁻¹=c.val := chosenConjugator_spec F a c
  have hf : F g*a*(F g)⁻¹=c.val := by
    simpa only [map_mul,map_inv,ha,c.property.1] using congrArg F hg
  refine ⟨g⁻¹*F g, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    (g⁻¹*F g)*a*(g⁻¹*F g)⁻¹ = g⁻¹*(F g*a*(F g)⁻¹)*g := by group
    _ = g⁻¹*c.val*g := by rw [hf]
    _ = a := by rw [← hg]; group

theorem rationalTwist_val (F : H →* H) (a : H) (ha : F a=a)
    (c : RationalConjugate F a) :
    (rationalTwist F a ha c).val = (chosenConjugator F a c)⁻¹ * F (chosenConjugator F a c) := rfl

theorem rational_centralizer_frobenius_square (F : H →* H) (a : H) (ha : F a=a)
    (c : RationalConjugate F a) (x : Centralizer a) :
    fixedCentralizerMap F c.val c.property.1 (rationalCentralizerTransport F a c x) =
      rationalCentralizerTransport F a c
        (rationalTwist F a ha c * fixedCentralizerMap F a ha x * (rationalTwist F a ha c)⁻¹) := by
  apply Subtype.ext
  change F (chosenConjugator F a c * x.val * (chosenConjugator F a c)⁻¹) =
    chosenConjugator F a c *
      (((chosenConjugator F a c)⁻¹ * F (chosenConjugator F a c)) * F x.val *
        ((chosenConjugator F a c)⁻¹ * F (chosenConjugator F a c))⁻¹) *
      (chosenConjugator F a c)⁻¹
  simp only [map_mul,map_inv]
  group
end Centralizers

section Components
variable {H : Type u} [Group H]
variable (A : AlgebraicComponentLanguage.{u,v} K)
variable (F : H →* H) (a : H)
variable (baseGeometry : A.Geometry (Centralizer a))
variable (classGeometry : ∀ c : RationalConjugate F a, A.Geometry (Centralizer c.val))
variable (imageLaw : PublishedComponentImageLaw A)
variable (hConjugation : ∀ c, A.Regular baseGeometry (classGeometry c)
  (rationalCentralizerTransport F a c).toMonoidHom)

include imageLaw hConjugation in
theorem rational_component_image (c : RationalConjugate F a) :
    (A.component baseGeometry).map (rationalCentralizerTransport F a c).toMonoidHom =
      A.component (classGeometry c) :=
  imageLaw.component_image baseGeometry (classGeometry c)
    (rationalCentralizerTransport F a c).toMonoidHom (hConjugation c)
    (rationalCentralizerTransport F a c).surjective

include imageLaw hConjugation in
theorem rational_component_normal (n0 : (A.component baseGeometry).Normal)
    (c : RationalConjugate F a) : (A.component (classGeometry c)).Normal := by
  rw [← rational_component_image A F a baseGeometry classGeometry imageLaw hConjugation c]
  exact n0.map (rationalCentralizerTransport F a c).toMonoidHom
    (rationalCentralizerTransport F a c).surjective

variable (n0 : (A.component baseGeometry).Normal)
def rationalComponentTransport (c : RationalConjugate F a) :
    letI := n0
    letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
    (Centralizer a) ⧸ A.component baseGeometry ≃*
      (Centralizer c.val) ⧸ A.component (classGeometry c) := by
  letI := n0
  letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
  exact QuotientGroup.congr _ _ (rationalCentralizerTransport F a c)
    (rational_component_image A F a baseGeometry classGeometry imageLaw hConjugation c)

theorem rationalComponentTransport_mk (c : RationalConjugate F a) (x : Centralizer a) :
    letI := n0
    letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
    rationalComponentTransport A F a baseGeometry classGeometry imageLaw hConjugation n0 c
      (QuotientGroup.mk' (A.component baseGeometry) x) =
      QuotientGroup.mk' (A.component (classGeometry c)) (rationalCentralizerTransport F a c x) := by
  letI := n0
  letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
  rfl

variable (ha : F a=a)
variable (hstable : A.component baseGeometry ≤
  (A.component baseGeometry).comap (fixedCentralizerMap F a ha))

include imageLaw hConjugation n0 hstable in
theorem rational_component_stable (c : RationalConjugate F a) :
    A.component (classGeometry c) ≤
      (A.component (classGeometry c)).comap (fixedCentralizerMap F c.val c.property.1) := by
  intro y hy
  rw [← rational_component_image A F a baseGeometry classGeometry imageLaw hConjugation c] at hy ⊢
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨rationalTwist F a ha c * fixedCentralizerMap F a ha x * (rationalTwist F a ha c)⁻¹,
    n0.conj_mem _ (hstable hx) _, ?_⟩
  exact (rational_centralizer_frobenius_square F a ha c x).symm

def rationalComponentFrobenius (c : RationalConjugate F a) :
    letI := n0
    letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
    (Centralizer c.val) ⧸ A.component (classGeometry c) →*
      (Centralizer c.val) ⧸ A.component (classGeometry c) := by
  letI := n0
  letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
  exact QuotientGroup.map _ _ (fixedCentralizerMap F c.val c.property.1)
    (rational_component_stable A F a baseGeometry classGeometry imageLaw hConjugation n0 ha hstable c)

theorem rationalComponentFrobenius_mk (c : RationalConjugate F a) (x : Centralizer c.val) :
    letI := n0
    letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
    rationalComponentFrobenius A F a baseGeometry classGeometry imageLaw hConjugation n0 ha hstable c
      (QuotientGroup.mk' (A.component (classGeometry c)) x) =
      QuotientGroup.mk' (A.component (classGeometry c)) (fixedCentralizerMap F c.val c.property.1 x) := by
  letI := n0
  letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
  rfl

theorem rational_component_quotient_square (c : RationalConjugate F a)
    (x : (Centralizer a) ⧸ A.component baseGeometry) :
    letI := n0
    letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
    rationalComponentFrobenius A F a baseGeometry classGeometry imageLaw hConjugation n0 ha hstable c
      (rationalComponentTransport A F a baseGeometry classGeometry imageLaw hConjugation n0 c x) =
      rationalComponentTransport A F a baseGeometry classGeometry imageLaw hConjugation n0 c
        (QuotientGroup.mk' (A.component baseGeometry) (rationalTwist F a ha c) *
          QuotientGroup.map _ _ (fixedCentralizerMap F a ha) hstable x *
          (QuotientGroup.mk' (A.component baseGeometry) (rationalTwist F a ha c))⁻¹) := by
  letI := n0
  letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (A.component baseGeometry) x
  change QuotientGroup.mk' (A.component (classGeometry c))
      (fixedCentralizerMap F c.val c.property.1 (rationalCentralizerTransport F a c y)) =
    QuotientGroup.mk' (A.component (classGeometry c))
      (rationalCentralizerTransport F a c
        (rationalTwist F a ha c * fixedCentralizerMap F a ha y * (rationalTwist F a ha c)⁻¹))
  exact congrArg (QuotientGroup.mk' (A.component (classGeometry c)))
    (rational_centralizer_frobenius_square F a ha c y)

theorem rational_all_class_inputs {s t : ℕ} :
    letI := n0
    ∀ (pc : Multiplicative (evenSigns s t) →* (Centralizer a) ⧸ A.component baseGeometry)
      (hc : OriginalComponentInput pc (QuotientGroup.map _ _ (fixedCentralizerMap F a ha) hstable)),
    ∀ c : RationalConjugate F a,
      letI := rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
      OriginalComponentInput
      ((rationalComponentTransport A F a baseGeometry classGeometry imageLaw hConjugation n0 c).toMonoidHom.comp pc)
      (rationalComponentFrobenius A F a baseGeometry classGeometry imageLaw hConjugation n0 ha hstable c) := by
  letI := n0
  intro pc hc
  letI (c : RationalConjugate F a) : (A.component (classGeometry c)).Normal :=
    rational_component_normal A F a baseGeometry classGeometry imageLaw hConjugation n0 c
  exact all_class_twisted_inputs pc _ hc
    (rationalComponentTransport A F a baseGeometry classGeometry imageLaw hConjugation n0)
    (fun c => QuotientGroup.mk' (A.component baseGeometry) (rationalTwist F a ha c))
    (rationalComponentFrobenius A F a baseGeometry classGeometry imageLaw hConjugation n0 ha hstable)
    (rational_component_quotient_square A F a baseGeometry classGeometry imageLaw hConjugation n0 ha hstable)
end Components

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


variable (classGeometry : ∀ c : RationalConjugate (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin),
  A.Geometry (Centralizer c.val))
variable (hClassModel : ∀ c, A.SubgroupModel regularAmbientGeometry
  (Centralizer c.val) (classGeometry c))
variable (hConjugation : ∀ c, A.Regular regularCentralizerGeometry (classGeometry c)
  (rationalCentralizerTransport (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) c).toMonoidHom)

include hfaith hpi hterminal hClassModel in
/-- All actual rational geometric conjugates receive the complete sign/component
input, using the SAME original fixed-class theorem and derived twist transport.
No base pc/hc, component equality, transport or twist is an original premise. -/
theorem original_all_rational_component_inputs :
    letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
    ∀ c : RationalConjugate (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin),
      letI := rational_component_normal A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry
        classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) c
      ∃ pc : Multiplicative (evenSigns s t) →*
          (Centralizer c.val) ⧸ A.component (classGeometry c),
        OriginalComponentInput pc
          (rationalComponentFrobenius A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry
            classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T)
            (by rw [regularFrobenius_spin, huSpin]) (OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma (matrixFrobeniusSO J X sigma FC M.field_matrix) (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) (original_multiplicity_frobenius lengths J X B reduce embed L sigma FC A U ambientGeometry radicalLaws M) (original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi) (regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj))) c) := by
  letI := original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T
  have hfixed : (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) = (spin (terminalCentreMap alpha beta) uSpin) := by rw [regularFrobenius_spin, huSpin]
  have hstable : A.component regularCentralizerGeometry ≤
      (A.component regularCentralizerGeometry).comap
        (fixedCentralizerMap (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) hfixed) := OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma (matrixFrobeniusSO J X sigma FC M.field_matrix) (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) (original_multiplicity_frobenius lengths J X B reduce embed L sigma FC A U ambientGeometry radicalLaws M) (original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi) (regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj))
  obtain ⟨pc,hc⟩ :=
    OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta hfaith eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FC U radicalLaws M FS hFS huSpin hpi FT hterminal
  have hbase : OriginalComponentInput pc
      (QuotientGroup.map _ _ (fixedCentralizerMap (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) hfixed) hstable) := hc
  have hall := rational_all_class_inputs A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry
    classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) hfixed hstable pc hbase
  intro c
  letI := rational_component_normal A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry
    classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) c
  exact ⟨(rationalComponentTransport A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry
    classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) c).toMonoidHom.comp pc, hall c⟩

end Original
end Feit.OddDOriginalRepeatedRationalClassesR67
