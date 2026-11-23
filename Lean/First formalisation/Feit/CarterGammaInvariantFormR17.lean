import Feit.FiniteActionPositiveFormR17
import Feit.CarterAdditiveGalleryR15
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The original finite Weyl group acts on the span of the actual relative
Gamma. Averaging on this span gives a positive invariant rational form.
Neither faithfulness nor spanning of the whole quotient is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaInvariantFormR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

/-- A literal subgroup of the original finite normalizer quotient. -/
def invariantGroup : Subgroup D.W where
  carrier := {w | C.imageSimple w J = J ∧
    ∀ a, C.act w a ∈ Gamma C hgeo longest J rho ↔ a ∈ Gamma C hgeo longest J rho}
  one_mem' := by
    constructor
    · simp [RootCoordinates.imageSimple, RootCoordinates.act]
    · intro a
      simp [RootCoordinates.act]
  mul_mem' := by
    intro w v hw hv
    constructor
    · rw [CarterAdditiveGalleryR15.imageSimple_mul, hv.1, hw.1]
    · intro a
      have he : C.act (w * v) a = C.act w (C.act v a) := by
        simp [RootCoordinates.act]
      rw [he, hw.2, hv.2]
  inv_mem' := by
    intro w hw
    constructor
    · have hi := CarterLongestConjugationR15.imageSimple_inv C w J
      rwa [hw.1] at hi
    · intro a
      have hi := hw.2 (C.act w⁻¹ a)
      have he : C.act w (C.act w⁻¹ a) = a := by simp [RootCoordinates.act]
      rw [he] at hi
      exact hi.symm

local notation "H" => invariantGroup C hgeo longest J rho
local instance invariantGroupFintype : Fintype H := Fintype.ofFinite H

def quotientAction : H →* (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan J) where
  toFun w := relativeEquiv C J w.val w.property.1
  map_one' := by
    apply LinearEquiv.ext
    intro q
    refine Submodule.Quotient.induction_on _ q ?_
    intro x
    change (C.rootSpan J).mkQ ((C.rootWeyl 1) • x) = (C.rootSpan J).mkQ x
    simp only [map_one, one_smul]
  map_mul' := by
    intro w v
    apply LinearEquiv.ext
    intro q
    change relativeAction C J (w.val * v.val)
        (span_stable C J (w.val * v.val) (w * v).property.1) q =
      relativeAction C J w.val (span_stable C J w.val w.property.1)
        (relativeAction C J v.val (span_stable C J v.val v.property.1) q)
    exact congrArg (fun f : (X ⧸ C.rootSpan J) →ₗ[ℚ] (X ⧸ C.rootSpan J) => f q)
      (relativeAction_mul C J w.val v.val
        (span_stable C J w.val w.property.1) (span_stable C J v.val v.property.1)
        (span_stable C J (w.val * v.val) (w * v).property.1))

theorem quotientAction_image (w : H) :
    (quotientAction C hgeo longest J rho w) '' relativeGamma C hgeo longest J rho =
      relativeGamma C hgeo longest J rho := by
  ext q
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨C.act w.val a, (w.property.2 a).mpr ha, ?_⟩
    exact (relativeEquiv_root C J w.val w.property.1 a).symm
  · rintro ⟨a, ha, rfl⟩
    have he : C.act w.val (C.act w.val⁻¹ a) = a := by simp [RootCoordinates.act]
    have hz : C.act w.val⁻¹ a ∈ Gamma C hgeo longest J rho := by
      apply (w.property.2 _).mp
      rwa [he]
    refine ⟨relativeRoot C J (C.act w.val⁻¹ a), ⟨_, hz, rfl⟩, ?_⟩
    change relativeEquiv C J w.val w.property.1 _ = _
    rw [relativeEquiv_root, he]

def rootSpace : Submodule ℚ (X ⧸ C.rootSpan J) :=
  Submodule.span ℚ (relativeGamma C hgeo longest J rho)

local notation "V" => rootSpace C hgeo longest J rho

theorem rootSpace_map (w : H) :
    Submodule.map (quotientAction C hgeo longest J rho w).toLinearMap V = V := by
  change (Submodule.span ℚ (relativeGamma C hgeo longest J rho)).map _ = _
  rw [Submodule.map_span]
  change Submodule.span ℚ ((quotientAction C hgeo longest J rho w) ''
    relativeGamma C hgeo longest J rho) = V
  rw [quotientAction_image]
  rfl

def spanAction : H →* V ≃ₗ[ℚ] V where
  toFun w := (quotientAction C hgeo longest J rho w).ofSubmodules V V
    (rootSpace_map C hgeo longest J rho w)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change quotientAction C hgeo longest J rho 1 (x : X ⧸ C.rootSpan J) = x
    rw [map_one]
    rfl
  map_mul' := by
    intro w v
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change quotientAction C hgeo longest J rho (w * v) (x : X ⧸ C.rootSpan J) =
      quotientAction C hgeo longest J rho w
        (quotientAction C hgeo longest J rho v (x : X ⧸ C.rootSpan J))
    rw [map_mul]
    rfl

theorem spanAction_val (w : H) (x : V) :
    (spanAction C hgeo longest J rho w x : X ⧸ C.rootSpan J) =
      relativeEquiv C J w.val w.property.1 x := rfl

instance rootSpaceFiniteDimensional : FiniteDimensional ℚ V :=
  FiniteDimensional.span_of_finite ℚ
    (CarterGammaCorootGeometryR17.relativeGamma_finite C hgeo longest J rho)

def form : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
  FiniteActionPositiveFormR17.form (spanAction C hgeo longest J rho) (Module.finBasis ℚ V)

theorem form_symmetric (x y : V) : form C hgeo longest J rho x y = form C hgeo longest J rho y x :=
  FiniteActionPositiveFormR17.symmetric _ _ x y

theorem form_positive (x : V) (hx : x ≠ 0) : 0 < form C hgeo longest J rho x x :=
  FiniteActionPositiveFormR17.positive _ _ x hx

theorem form_invariant (w : H) (x y : V) :
    form C hgeo longest J rho (spanAction C hgeo longest J rho w x)
      (spanAction C hgeo longest J rho w y) = form C hgeo longest J rho x y :=
  FiniteActionPositiveFormR17.invariant _ _ w x y

def rootVector (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho) : V :=
  ⟨q, Submodule.subset_span hq⟩

theorem rootVector_ne_zero (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) : rootVector C hgeo longest J rho q hq ≠ 0 := by
  intro h
  apply CarterGammaCanonicalReflectionR17.vector_ne_zero C hgeo longest J rho q hq
  exact congrArg Subtype.val h

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

def chosenElement (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho) : H :=
  ⟨CarterGammaCanonicalReflectionR17.chosenWeyl C hBN hroot hgeo longest J rho q hq,
    (CarterGammaCanonicalReflectionR17.chosen_pair C hBN hroot hgeo longest J rho q hq).1,
    fun a => CarterPairGammaActionR16.act_mem_iff C hBN hroot hgeo longest J rho _
      (CarterGammaCanonicalReflectionR17.chosen_pair C hBN hroot hgeo longest J rho q hq) a⟩

theorem chosenAction_val (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) (x : V) :
    (spanAction C hgeo longest J rho (chosenElement C hgeo longest J rho hBN hroot q hq) x :
      X ⧸ C.rootSpan J) = CarterGammaCanonicalReflectionR17.action
        C hBN hroot hgeo longest J rho q hq x := rfl

theorem chosenAction_root (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    spanAction C hgeo longest J rho (chosenElement C hgeo longest J rho hBN hroot q hq)
      (rootVector C hgeo longest J rho q hq) = -rootVector C hgeo longest J rho q hq := by
  apply Subtype.ext
  change CarterGammaCanonicalReflectionR17.action C hBN hroot hgeo longest J rho q hq q = -q
  exact CarterGammaCanonicalReflectionR17.action_neg C hBN hroot hgeo longest J rho q hq

theorem chosenAction_formula (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) (x : V) :
    spanAction C hgeo longest J rho (chosenElement C hgeo longest J rho hBN hroot q hq) x =
      x - CarterGammaCanonicalReflectionR17.coroot C hBN hroot hgeo longest J rho q hq x •
        rootVector C hgeo longest J rho q hq := by
  apply Subtype.ext
  change CarterGammaCanonicalReflectionR17.action C hBN hroot hgeo longest J rho q hq x =
    (x : X ⧸ C.rootSpan J) -
      CarterGammaCanonicalReflectionR17.coroot C hBN hroot hgeo longest J rho q hq x • q
  rw [CarterGammaCanonicalReflectionR17.action_eq_reflection, Module.reflection_apply]

theorem coroot_form (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) (x : V) :
    2 * form C hgeo longest J rho (rootVector C hgeo longest J rho q hq) x =
      CarterGammaCanonicalReflectionR17.coroot C hBN hroot hgeo longest J rho q hq x *
        form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
          (rootVector C hgeo longest J rho q hq) := by
  have hi := form_invariant C hgeo longest J rho
    (chosenElement C hgeo longest J rho hBN hroot q hq)
    (rootVector C hgeo longest J rho q hq) x
  rw [chosenAction_root, chosenAction_formula] at hi
  simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, smul_eq_mul] at hi
  linarith

theorem form_nonpos_of_coroot_nonpos (q r : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hr : r ∈ relativeGamma C hgeo longest J rho)
    (h : CarterGammaCanonicalReflectionR17.coroot C hBN hroot hgeo longest J rho q hq r ≤ 0) :
    form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
      (rootVector C hgeo longest J rho r hr) ≤ 0 := by
  have hp := form_positive C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
    (rootVector_ne_zero C hgeo longest J rho q hq)
  have hc := coroot_form C hgeo longest J rho hBN hroot q hq
    (rootVector C hgeo longest J rho r hr)
  have hm := mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hp)
  change 2 * form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
      (rootVector C hgeo longest J rho r hr) =
    CarterGammaCanonicalReflectionR17.coroot C hBN hroot hgeo longest J rho q hq r *
      form C hgeo longest J rho (rootVector C hgeo longest J rho q hq)
        (rootVector C hgeo longest J rho q hq) at hc
  linarith

end Feit.CarterGammaInvariantFormR17
