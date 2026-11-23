import Feit.CarterGammaSimpleFamilyR17
import Feit.TwoInvolutionAlternatingCollisionR17

/-! Distinct members of the constructed rational simple-ray family have
distinct actual Weyl reflections. Their alternating words first agree at
the actual order of the product, without a presentation or braid input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaSimpleReflectionPairsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterGammaSimpleFamilyR17 CarterGammaReflectionGenerationR17
open CoxeterHeckePresentationR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)

def simpleReflection (q : T) : D.W :=
  chosenWeyl C hBN hroot hgeo longest J rho q (hT q q.property)

theorem simpleReflection_sq (q : T) :
    simpleReflection C hBN hroot hgeo longest J rho T hT q *
      simpleReflection C hBN hroot hgeo longest J rho T hT q = 1 := by
  simpa only [simpleReflection, pow_two] using
    (chosen_spec C hBN hroot hgeo longest J rho q (hT q q.property)).1

theorem simpleReflection_injective
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))) :
    Function.Injective (simpleReflection C hBN hroot hgeo longest J rho T hT) := by
  intro q r hw
  have heW :
      (⟨chosenWeyl C hBN hroot hgeo longest J rho q (hT q q.property),
        (chosen_pair C hBN hroot hgeo longest J rho q (hT q q.property)).1⟩ :
          {w : D.W // C.imageSimple w J = J}) =
      ⟨chosenWeyl C hBN hroot hgeo longest J rho r (hT r r.property),
        (chosen_pair C hBN hroot hgeo longest J rho r (hT r r.property)).1⟩ :=
    Subtype.ext hw
  have he := congrArg (fun w : {w : D.W // C.imageSimple w J = J} =>
    relativeEquiv C J w.val w.property) heW
  change action C hBN hroot hgeo longest J rho q (hT q q.property) =
    action C hBN hroot hgeo longest J rho r (hT r r.property) at he
  have hc := congrArg
    (fun e : (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan J) => e (q : X ⧸ C.rootSpan J)) he
  change action C hBN hroot hgeo longest J rho q (hT q q.property) q =
    action C hBN hroot hgeo longest J rho r (hT r r.property) q at hc
  rw [action_neg, action_eq_reflection, Module.reflection_apply] at hc
  apply hlin.eq_of_smul_apply_eq_smul_apply (2 : ℚ)
    (coroot C hBN hroot hgeo longest J rho r (hT r r.property) q) q r (by norm_num)
  rw [two_smul]
  calc
    (q : X ⧸ C.rootSpan J) + q = q - (-q) := by abel
    _ = q - (q - coroot C hBN hroot hgeo longest J rho r (hT r r.property) q • r) :=
      congrArg (fun x : X ⧸ C.rootSpan J => q - x) hc
    _ = coroot C hBN hroot hgeo longest J rho r (hT r r.property) q • r :=
      sub_sub_cancel _ _

theorem first_collision
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (q r : T) (hne : q ≠ r) :
    let s := simpleReflection C hBN hroot hgeo longest J rho T hT q
    let t := simpleReflection C hBN hroot hgeo longest J rho T hT r
    2 ≤ orderOf (s * t) ∧
      word id (CoxeterSystem.alternatingWord s t (orderOf (s * t))) =
        word id (CoxeterSystem.alternatingWord t s (orderOf (s * t))) ∧
      ∀ n, 0 < n → n < orderOf (s * t) →
        word id (CoxeterSystem.alternatingWord s t n) ≠
          word id (CoxeterSystem.alternatingWord t s n) := by
  apply TwoInvolutionAlternatingCollisionR17.first_collision
  · exact simpleReflection_sq C hBN hroot hgeo longest J rho T hT q
  · exact simpleReflection_sq C hBN hroot hgeo longest J rho T hT r
  · exact fun h => hne (simpleReflection_injective C hBN hroot hgeo longest J rho T hT hlin h)

theorem exists_simple_reflection_family (hJ : J ⊆ b.support) :
    ∃ (T : Finset (X ⧸ C.rootSpan J))
      (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho),
      (∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho) ∧
      LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) ∧
      Function.Injective (simpleReflection C hBN hroot hgeo longest J rho T hT) ∧
      generatorSubgroup C hBN hroot hgeo longest J rho T =
        reflectionSubgroup C hBN hroot hgeo longest J rho := by
  obtain ⟨T, hpos, hlin, _hspan, _hgen, _hext, hsub, _hadapt⟩ :=
    exists_simple_family C hBN hroot hgeo longest J hJ rho
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hpos q hq
    exact ⟨a, ha.1, he⟩
  exact ⟨T, hTall, hpos, hlin,
    simpleReflection_injective C hBN hroot hgeo longest J rho T hTall hlin, hsub⟩

end Feit.CarterGammaSimpleReflectionPairsR17
