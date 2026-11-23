import Feit.CarterFaithfulRelativeActionR17
import Feit.CarterGammaCoxeterPresentationR17

/-! Identify the retained principal Carter walls on the SAME actual roots.
The existing canonical-reflection uniqueness and faithful quotient action
give the actual Weyl reflection. No selected family is chosen here and no
abstract Weyl-group identification substitutes for a root equality. The
last theorem rewrites the SAME selected Coxeter entry as the actual root
reflection product order; the A4 coordinate evaluation remains separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E8OriginalPrincipalWallsR58
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterGammaSimpleReflectionPairsR17 CarterGammaCoxeterPresentationR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {d : ℕ} (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))

/-- The principal canonical wall is the reflection of its actual ambient root. -/
theorem chosenWeyl_eq_root_reflection (a : I)
    (ha : relativeRoot C ∅ a ∈ relativeGamma C hgeo longest ∅ rho) :
    chosenWeyl C hBN hroot hgeo longest ∅ rho (relativeRoot C ∅ a) ha =
      C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a) := by
  let w := C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)
  have hw : C.imageSimple w ∅ = ∅ := by simp only [RootCoordinates.imageSimple, Finset.map_empty]
  have hneg : relativeEquiv C ∅ w hw (relativeRoot C ∅ a) = -relativeRoot C ∅ a := by
    change (C.rootSpan ∅).mkQ ((C.rootWeyl w) • P.root a) =
      -(C.rootSpan ∅).mkQ (P.root a)
    simp only [w, MulEquiv.apply_symm_apply, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply_self, map_neg]
  have hline : ∀ x : X ⧸ C.rootSpan ∅,
      relativeEquiv C ∅ w hw x - x ∈ Submodule.span ℚ {relativeRoot C ∅ a} := by
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro v
    change (C.rootSpan ∅).mkQ ((C.rootWeyl w) • v) - (C.rootSpan ∅).mkQ v ∈
      Submodule.span ℚ {(C.rootSpan ∅).mkQ (P.root a)}
    simp only [w, MulEquiv.apply_symm_apply, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply, map_sub, map_smul]
    refine Submodule.mem_span_singleton.mpr ⟨-(P.coroot' a v), ?_⟩
    simp only [neg_smul]
    abel
  have he := action_eq_actual C hBN hroot hgeo longest ∅ rho
    (relativeRoot C ∅ a) ha w hw hneg hline
  exact CarterFaithfulRelativeActionR17.eq_of_relativeEquiv_eq C ∅
    (Finset.empty_subset _) _ w
    (chosen_pair C hBN hroot hgeo longest ∅ rho (relativeRoot C ∅ a) ha).1 hw he

/-- Use the actual root equality for a member of the GIVEN selected family. -/
theorem simpleReflection_eq_root_reflection
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest ∅ rho)
    (q : T) (a : I) (hqa : q.val = relativeRoot C ∅ a) :
    simpleReflection C hBN hroot hgeo longest ∅ rho T hT q =
      C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a) := by
  have ha : relativeRoot C ∅ a ∈ relativeGamma C hgeo longest ∅ rho :=
    hqa ▸ hT q q.property
  simpa only [simpleReflection, hqa] using
    chosenWeyl_eq_root_reflection C hBN hroot hgeo longest rho a ha

/-- The SAME Coxeter entry is the product order of the two actual roots. -/
theorem matrix_eq_root_product_order
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest ∅ rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
    (q r : T) (a a' : I)
    (hqa : q.val = relativeRoot C ∅ a) (hra : r.val = relativeRoot C ∅ a') :
    matrix C hBN hroot hgeo longest ∅ rho T hT hlin q r =
      orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P a') := by
  rw [matrix_apply,
    simpleReflection_eq_root_reflection C hBN hroot hgeo longest rho T hT q a hqa,
    simpleReflection_eq_root_reflection C hBN hroot hgeo longest rho T hT r a' hra,
    ← map_mul]
  exact C.rootWeyl.symm.orderOf_eq _

end Feit.E8OriginalPrincipalWallsR58
