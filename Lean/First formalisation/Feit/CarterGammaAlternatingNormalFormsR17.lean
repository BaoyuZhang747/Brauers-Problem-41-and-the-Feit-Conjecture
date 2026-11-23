import Feit.CarterGammaSimpleReflectionPairsR17
import Feit.TwoInvolutionAlternatingNormalFormsR17

/-! The same actual Gamma reflections are nonidentity. Their literal
same-family alternating words cannot equal a shorter alternating word up
to the actual product order. Global reducedness is a separate consequence. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaAlternatingNormalFormsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterGammaSimpleReflectionPairsR17 CoxeterHeckePresentationR2

theorem word_alternating_map {B H : Type*} [Monoid H] (f : B → H)
    (i j : B) (n : ℕ) :
    word f (CoxeterSystem.alternatingWord i j n) =
      word id (CoxeterSystem.alternatingWord (f i) (f j) n) := by
  induction n generalizing i j with
  | zero => simp [word, CoxeterSystem.alternatingWord]
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simpa only [word, List.map_concat, List.prod_concat, id_eq] using
      congrArg (fun x : H => x * f j) (ih j i)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)

theorem simpleReflection_ne_one (q : T) :
    simpleReflection C hBN hroot hgeo longest J rho T hT q ≠ 1 := by
  intro hw
  change chosenWeyl C hBN hroot hgeo longest J rho q (hT q q.property) = 1 at hw
  have hfixed : action C hBN hroot hgeo longest J rho q (hT q q.property) q = q := by
    obtain ⟨a, ha, he⟩ := hT q q.property
    have hact : C.act (chosenWeyl C hBN hroot hgeo longest J rho q
        (hT q q.property)) a = a := by
      rw [hw]
      simp [RootCoordinates.act]
    have hf : action C hBN hroot hgeo longest J rho q (hT q q.property)
        (relativeRoot C J a) = relativeRoot C J a := by
      change relativeEquiv C J _ _ (relativeRoot C J a) = relativeRoot C J a
      rw [relativeEquiv_root, hact]
    exact (congrArg (action C hBN hroot hgeo longest J rho q (hT q q.property))
      he.symm).trans (hf.trans he)
  have hneg : (q : X ⧸ C.rootSpan J) = -q :=
    hfixed.symm.trans (action_neg C hBN hroot hgeo longest J rho q (hT q q.property))
  have hz : (2 : ℚ) • (q : X ⧸ C.rootSpan J) = 0 := by
    rw [two_smul]
    calc
      (q : X ⧸ C.rootSpan J) + q = q + (-q) := congrArg (fun x : X ⧸ C.rootSpan J => (q : X ⧸ C.rootSpan J) + x) hneg
      _ = 0 := add_neg_cancel _
  exact vector_ne_zero C hgeo longest J rho q (hT q q.property)
    ((smul_eq_zero.mp hz).resolve_left (by norm_num))

theorem alternating_ne_shorter (q r : T) (n k : ℕ) (hk : k < n)
    (hm : n ≤ orderOf
      (simpleReflection C hBN hroot hgeo longest J rho T hT q *
        simpleReflection C hBN hroot hgeo longest J rho T hT r)) :
    word (simpleReflection C hBN hroot hgeo longest J rho T hT)
        (CoxeterSystem.alternatingWord q r n) ≠
      word (simpleReflection C hBN hroot hgeo longest J rho T hT)
        (CoxeterSystem.alternatingWord q r k) ∧
    word (simpleReflection C hBN hroot hgeo longest J rho T hT)
        (CoxeterSystem.alternatingWord q r n) ≠
      word (simpleReflection C hBN hroot hgeo longest J rho T hT)
        (CoxeterSystem.alternatingWord r q k) := by
  simpa only [
    word_alternating_map (simpleReflection C hBN hroot hgeo longest J rho T hT) q r n,
    word_alternating_map (simpleReflection C hBN hroot hgeo longest J rho T hT) q r k,
    word_alternating_map (simpleReflection C hBN hroot hgeo longest J rho T hT) r q k] using
    TwoInvolutionAlternatingNormalFormsR17.alternating_ne_shorter
      (simpleReflection C hBN hroot hgeo longest J rho T hT q)
      (simpleReflection C hBN hroot hgeo longest J rho T hT r)
      (simpleReflection_sq C hBN hroot hgeo longest J rho T hT q)
      (simpleReflection_sq C hBN hroot hgeo longest J rho T hT r)
      (simpleReflection_ne_one C hBN hroot hgeo longest J rho T hT q)
      (simpleReflection_ne_one C hBN hroot hgeo longest J rho T hT r) n k hk hm

end Feit.CarterGammaAlternatingNormalFormsR17
