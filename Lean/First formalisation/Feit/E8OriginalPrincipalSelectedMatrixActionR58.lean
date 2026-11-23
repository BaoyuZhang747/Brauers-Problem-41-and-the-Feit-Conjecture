import Feit.E8OriginalPrincipalSelectedLabelsR58
import Feit.E8OriginalPrincipalRootOrdersR58
import Feit.E8A4AdjacentCoordinatesR58

/-! Assemble the original restricted-root calculation on the SAME selected T.
The root embedding, natural integral coordinates, coroot pairing, and actual
positive-normalizer square concern the original roots before any labels are
chosen. The two equivalences and the numerical matrix and action laws are
derived together. No selected-family, matrix, or permutation outcome is an
input. ReturnBase supplies the displayed base equality on its SAME tuple;
its actual empty-Levi specialization remains a separate application gate. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E8OriginalPrincipalSelectedMatrixActionR58
open TypeA4PairGlueLatticeR20 TypeA4LatticeRationalFormR20
open TypeA4PairGlueFormR20 TypeA4PairPositiveLiftR20
open E8A4RestrictedPositiveSupportR58 E8A4AdjacentCoordinatesR58
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCoxeterPresentationR17

private theorem center_pair_injective :
    Function.Injective (fun x : WeightPair => (center x.1, center x.2)) := by
  intro x y h
  exact Prod.ext (center_injective (congrArg Prod.fst h))
    (center_injective (congrArg Prod.snd h))

private theorem center_integral (i : Label) :
    (center (integralAdjacent i).1, center (integralAdjacent i).2) = adjacent i := by
  cases i <;> simp only [integralAdjacent, adjacent, center_root, map_zero]

private theorem cartan_off_diagonal (i j : Label) (h : i ≠ j) :
    cartanEntry i j = 0 ∨ cartanEntry i j = -1 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hij : i ≠ j := fun he => h (congrArg Sum.inl he)
      simp only [cartanEntry, if_neg hij]
      split_ifs <;> simp
    | inr j => exact Or.inl rfl
  | inr i =>
    cases j with
    | inl j => exact Or.inl rfl
    | inr j =>
      have hij : i ≠ j := fun he => h (congrArg Sum.inr he)
      simp only [cartanEntry, if_neg hij]
      split_ifs <;> simp

variable {G I X Y A Z : Type*} [Group G] [Fintype G] [Fintype I] [Fintype A]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Z] [Module ℚ Z]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {d : ℕ} (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))
  (Q : RootPairing A ℚ X Z) [Q.IsCrystallographic] [Q.IsReduced]
  (beta : Q.Base) (coordinate : X →ₗ[ℚ] V)
  (hinj : Function.Injective coordinate)
  (hpositive : ∀ a, beta.IsPos a ↔ Positive (coordinate (Q.root a)))
  (hcoverage : ∀ x, Positive x → ∃ a, coordinate (Q.root a) = x)
  (rootIndex : A ↪ I) (hrootIndex : ∀ a, Q.root a = P.root (rootIndex a))
  (rootStar : I → WeightPair)
  (hnatural : ∀ a, coordinate (P.root a) = (center (rootStar a).1, center (rootStar a).2))
  (hpairing : ∀ a a', P.pairing a a' = pairForm (rootStar a) (rootStar a'))

include hinj hpositive hcoverage hrootIndex hnatural hpairing in
/-- Derive all eight generator labels, matrix entries, and the literal
positive-power action on the GIVEN selected family and its GIVEN tau. -/
theorem exists_selected_matrix_action
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hbase : T = beta.support.image ((C.rootSpan ∅).mkQ ∘ Q.root))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest ∅ rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
    (u : D.W) (hu : C.imageSimple u ∅ = ∅) (r : ℕ)
    (hrootAction : ∀ a, coordinate ((C.rootWeyl u) • P.root a) =
      (center (((positiveLift.toEquiv ^ r) (rootStar a)).1),
        center (((positiveLift.toEquiv ^ r) (rootStar a)).2)))
    (tau : Equiv.Perm T)
    (haction : ∀ q : T, ∃ c : ℚ, 0 < c ∧
      relativeEquiv C ∅ u hu q.val = c • (tau q : X ⧸ C.rootSpan ∅)) :
    ∃ e : Label ≃ beta.support, ∃ ell : Label ≃ T,
      (∀ i, coordinate (Q.root (e i).val) = adjacent i) ∧
      (∀ i, (ell i : X ⧸ C.rootSpan ∅) =
        (C.rootSpan ∅).mkQ (Q.root (e i).val)) ∧
      (∀ i j, matrix C hBN hroot hgeo longest ∅ rho T hT hlin (ell i) (ell j) =
        if i = j then 1 else if cartanEntry i j = 0 then 2 else 3) ∧
      (∀ i, tau (ell i) = ell ((labelTurn ^ r) i)) := by
  have weights (a : A) (i : Label) (ha : coordinate (Q.root a) = adjacent i) :
      rootStar (rootIndex a) = integralAdjacent i := by
    apply center_pair_injective
    calc
      (center (rootStar (rootIndex a)).1, center (rootStar (rootIndex a)).2) =
          coordinate (P.root (rootIndex a)) := (hnatural _).symm
      _ = coordinate (Q.root a) := congrArg coordinate (hrootIndex a).symm
      _ = adjacent i := ha
      _ = (center (integralAdjacent i).1, center (integralAdjacent i).2) :=
        (center_integral i).symm
  have hactual (a : A) (i : Label) (ha : coordinate (Q.root a) = adjacent i) :
      coordinate ((C.rootWeyl u) • Q.root a) = adjacent ((labelTurn ^ r) i) := by
    rw [hrootIndex, hrootAction, weights a i ha, positive_lift_power_root]
    exact center_integral _
  obtain ⟨e, ell, he, hell, htau⟩ :=
    E8OriginalPrincipalSelectedLabelsR58.exists_selected_labels_with_action
      C Q beta coordinate hinj hpositive hcoverage T hbase hlin u hu
      (labelTurn ^ r : Equiv.Perm Label) hactual tau haction
  refine ⟨e, ell, he, hell, ?_, htau⟩
  have hp (i j : Label) :
      P.pairing (rootIndex (e i).val) (rootIndex (e j).val) = cartanEntry i j := by
    rw [hpairing, weights _ _ (he i), weights _ _ (he j), integral_adjacent_pairing]
  have hidx (i j : Label) : rootIndex (e i).val = rootIndex (e j).val ↔ i = j := by
    constructor
    · intro h
      exact e.injective (Subtype.ext (rootIndex.injective h))
    · rintro rfl
      rfl
  intro i j
  have hsymm : P.pairing (rootIndex (e j).val) (rootIndex (e i).val) =
      P.pairing (rootIndex (e i).val) (rootIndex (e j).val) := by
    rw [hpairing, hpairing]
    exact pairForm_symmetric _ _
  have hcases : rootIndex (e i).val ≠ rootIndex (e j).val →
      P.pairing (rootIndex (e i).val) (rootIndex (e j).val) = 0 ∨
      P.pairing (rootIndex (e i).val) (rootIndex (e j).val) = -1 := by
    intro h
    rw [hp]
    exact cartan_off_diagonal i j (fun hij => h ((hidx i j).mpr hij))
  rw [E8OriginalPrincipalRootOrdersR58.selected_matrix_entry
    P C hBN hroot hgeo longest rho T hT hlin (ell i) (ell j)
    (rootIndex (e i).val) (rootIndex (e j).val)
    ((hell i).trans (congrArg (C.rootSpan ∅).mkQ (hrootIndex (e i).val)))
    ((hell j).trans (congrArg (C.rootSpan ∅).mkQ (hrootIndex (e j).val)))
    hsymm hcases, hp]
  simp only [hidx]

end Feit.E8OriginalPrincipalSelectedMatrixActionR58
