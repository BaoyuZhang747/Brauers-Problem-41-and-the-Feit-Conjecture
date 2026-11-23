import Feit.G2SplitOriginalGeometryR31
import Feit.CarterSimpleFrobeniusOrderR21
import Feit.CarterTorusPCoreR15
import Feit.GroupSchemeFixedPointActionR8

/-! The SAME original positive pinned E8 actor attachment.
The published input is the natural automorphism equivalence on the literal
fixed points of positive Fp^f.  It is not a recognition premise for the given
FieldAction.  The original point/root squares identify that FieldAction by
native root generation.  No character, tensor, matching or properness outcome
is supplied.  The designated split E8 model, its root parametrization and the
natural equivalence must be the SAME published model (source152 entry107).
This module does not construct the algebraic E8 model or certify its external
reference interpretation.  No scheme inverse is used, and f=1 is retained. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalPositiveActorR69
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open G2OriginalIsolatedOddR29

private def cyclicTransport {G S : Type*} [Group G] [Group S]
    (e : G ≃* S) (phi : MulAut G) :
    Subgroup.zpowers phi ≃* Subgroup.zpowers (MulAut.congr e phi) :=
  ((MulAut.congr e).subgroupMap (Subgroup.zpowers phi)).trans
    (MulEquiv.subgroupCongr ((MulAut.congr e).toMonoidHom.map_zpowers phi))

private def ambientTransport {G S : Type*} [Group G] [Group S]
    (e : G ≃* S) (phi : MulAut G) :
    Ambient phi ≃* Ambient (MulAut.congr e phi) :=
  SemidirectProduct.congr e (cyclicTransport e phi) (by
    intro a
    apply MulEquiv.ext
    intro g
    change e (a.val g) = e (a.val (e.symm (e g)))
    rw [e.symm_apply_apply])

private def recognitionTransport {G S : Type*} [Group G] [Group S]
    (e : G ≃* S) (phi : MulAut G) (psi : MulAut S)
    (hsame : MulAut.congr e phi = psi) (f : ℕ) (horder : orderOf phi = f)
    (natural : Ambient psi ≃* MulAut S)
    (hnormal : ∀ s : S, natural (SemidirectProduct.inl s) = MulAut.conj s)
    (hgenerator : natural (generatorElement psi) = psi) :
    FieldRecognition phi f := by
  subst psi
  let E := ambientTransport e phi
  refine
    { order := horder
      equivalence := E.trans (natural.trans (MulAut.congr e).symm)
      normal_value := ?_
      generator_value := ?_ }
  · intro g
    change (MulAut.congr e).symm (natural (E (SemidirectProduct.inl g))) =
      MulAut.conj g
    have hE : E (SemidirectProduct.inl g) = SemidirectProduct.inl (e g) := by
      apply SemidirectProduct.ext
      · rfl
      · apply Subtype.ext
        exact map_one (MulAut.congr e)
    rw [hE, hnormal]
    apply (MulAut.congr e).injective
    rw [MulEquiv.apply_symm_apply]
    apply MulEquiv.ext
    intro s
    change e g * s * (e g)⁻¹ = e (g * e.symm s * g⁻¹)
    simp only [map_mul, map_inv, e.apply_symm_apply]
  · change (MulAut.congr e).symm (natural (E (generatorElement phi))) = phi
    have hE : E (generatorElement phi) =
        generatorElement (MulAut.congr e phi) := by
      apply SemidirectProduct.ext
      · exact map_one e
      · apply Subtype.ext
        rfl
    rw [hE, hgenerator, MulEquiv.symm_apply_apply]

section Original
variable {G : Type} [Group G] [Fintype G] [simpleG : IsSimpleGroup G]
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (F : FieldAction C pin) (a0 : I)
  (hFrob : ∀ t : k, F.sigma t = t ^ p)
  (f : ℕ) (hf : 0 < f) (hcard : Fintype.card k = p ^ f)
  (K : Type) [Field K] [hClosed : IsAlgClosed K] [hChar : CharP K p]
  (H : Grp (Over (Spec (CommRingCat.of K)))) (Fp : End H)
  (ik : k →+* K)


variable (e : G ≃* (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
  (x : I → Multiplicative K →* (AlgebraicSchemeActionR8.base K ⟶ H.X))
  (hpin : ∀ (a : I) (t : k),
    (e (pin.x a (Multiplicative.ofAdd t))).val = x a (Multiplicative.ofAdd (ik t)))
  (hpositive : ∀ (a : I) (t : K),
    (GroupSchemeFixedPointActionR8.pointEnd K Fp) (x a (Multiplicative.ofAdd t)) = x a (Multiplicative.ofAdd (t ^ p)))

include simpleG hBN hroot hproduct pin F a0 hFrob f hf hClosed hChar
  K H Fp ik e x hpin hpositive in
/-- The literal original inclusion square and equality with the positive
fixed-point automorphism follow from the SAME root parametrizations. -/
theorem positive_field_binding :
    (∀ g : G, (e (F.phi g)).val = (GroupSchemeFixedPointActionR8.pointEnd K Fp) (e g).val) ∧
      MulAut.congr e F.phi = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) := by
  have hroots : ∀ (a : I) (t : k),
      e (F.phi (pin.x a (Multiplicative.ofAdd t))) =
        (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) (e (pin.x a (Multiplicative.ofAdd t))) := by
    intro a t
    apply Subtype.ext
    change (e (F.phi (pin.x a (Multiplicative.ofAdd t)))).val =
      (GroupSchemeFixedPointActionR8.pointEnd K Fp) (e (pin.x a (Multiplicative.ofAdd t))).val
    calc
      (e (F.phi (pin.x a (Multiplicative.ofAdd t)))).val =
          (e (pin.x a (Multiplicative.ofAdd (F.sigma t)))).val :=
        congrArg (fun g : G => (e g).val) (F.on_root_parameters a t)
      _ = x a (Multiplicative.ofAdd (ik (F.sigma t))) := hpin a (F.sigma t)
      _ = x a (Multiplicative.ofAdd ((ik t) ^ p)) := by rw [hFrob, map_pow]
      _ = (GroupSchemeFixedPointActionR8.pointEnd K Fp) (x a (Multiplicative.ofAdd (ik t))) := (hpositive a (ik t)).symm
      _ = (GroupSchemeFixedPointActionR8.pointEnd K Fp) (e (pin.x a (Multiplicative.ofAdd t))).val :=
        congrArg ((GroupSchemeFixedPointActionR8.pointEnd K Fp)) (hpin a t).symm
  have hle : C.generatedRoots Set.univ ≤
      MonoidHom.eqLocus (e.toMonoidHom.comp F.phi.toMonoidHom)
        ((EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf).toMonoidHom.comp e.toMonoidHom) := by
    rw [RootCoordinates.generatedRoots]
    refine iSup_le fun a => iSup_le fun _ => ?_
    intro g hg
    rw [← pin.range_eq a] at hg
    obtain ⟨t, rfl⟩ := hg
    change e (F.phi (pin.x a t)) = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) (e (pin.x a t))
    simpa only [_root_.ofAdd_toAdd] using hroots a (Multiplicative.toAdd t)
  have hsame : ∀ g : G, e (F.phi g) = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) (e g) := by
    intro g
    apply hle
    rw [CarterSimpleFieldPeriodR21.generatedRoots_univ_eq_top
      C hBN hroot hproduct pin a0]
    exact Subgroup.mem_top g
  refine ⟨fun g => congrArg Subtype.val (hsame g), ?_⟩
  apply MulEquiv.ext
  intro s
  change e (F.phi (e.symm s)) = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) s
  rw [hsame, e.apply_symm_apply]

variable (natural : Ambient (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) ≃* MulAut (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
  (hnormal : ∀ s : (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f), natural (SemidirectProduct.inl s) = MulAut.conj s)
  (hgenerator : natural (generatorElement (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)) = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf))

include simpleG hBN hroot hproduct pin F a0 hFrob f hf hcard hClosed hChar
  K H Fp ik e x hpin hpositive natural hnormal hgenerator in
/-- Construct recognition for the GIVEN FieldAction from the independently
published natural equivalence on the literal positive fixed-point model.
The field order is derived from the actual pinned finite field. -/
def original_field_recognition : FieldRecognition F.phi f :=
  recognitionTransport e F.phi (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)
    (positive_field_binding C hBN hroot hproduct pin F a0 hFrob f hf
      K H Fp ik e x hpin hpositive).2 f
    (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree
      C hBN hroot hproduct pin F a0 hFrob hcard)
    natural hnormal hgenerator

include simpleG hBN pin F f in
private theorem empty_levi_proper (A : FieldRecognition F.phi f) :
    C.levi (∅ : Finset I) < ⊤ := by
  rw [CarterTorusPCoreR15.levi_empty C]
  apply lt_top_iff_ne_top.mpr
  intro hT
  have hcenter : Subgroup.center G = ⊤ := by
    apply top_unique
    intro g _
    apply Subgroup.mem_center_iff.mpr
    intro z
    have hz : z ∈ D.T := by rw [hT]; exact Subgroup.mem_top z
    have hg : g ∈ D.T := by rw [hT]; exact Subgroup.mem_top g
    exact congrArg Subtype.val (hBN.torus_abelian ⟨z, hz⟩ ⟨g, hg⟩)
  rw [G2SplitOriginalGeometryR31.center_eq_bot F.phi f A] at hcenter
  exact bot_ne_top hcenter

include simpleG hBN hroot hproduct pin F a0 hFrob f hf hcard hClosed hChar
  K H Fp ik e x hpin hpositive natural hnormal hgenerator in
/-- The four exact actor/properness premises of the original E8 consumer,
together with the native positive-generator identification and exact order.
No character-specific covariance is asserted here. -/
theorem original_actor_and_properness :
    MulAut.congr e F.phi = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) ∧
    orderOf F.phi = f ∧
    Function.Surjective (CyclicLiftSourceTransportR14.action F.phi) ∧
    Subgroup.center G = ⊥ ∧
    Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ ∧
    C.levi (∅ : Finset I) < ⊤ := by
  let A := original_field_recognition C hBN hroot hproduct pin F a0 hFrob f hf
    hcard K H Fp ik e x hpin hpositive natural hnormal hgenerator
  refine ⟨(positive_field_binding C hBN hroot hproduct pin F a0 hFrob f hf
    K H Fp ik e x hpin hpositive).2, A.order, ?_,
    G2SplitOriginalGeometryR31.center_eq_bot F.phi f A,
    G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot F.phi f A,
    empty_levi_proper C hBN pin F f A⟩
  rw [G2OriginalIsolatedOddR29.action_eq F.phi f A]
  exact A.equivalence.surjective

end Original
end Feit.E8OriginalPositiveActorR69
