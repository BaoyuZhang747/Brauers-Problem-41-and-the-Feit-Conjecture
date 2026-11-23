import Feit.EvenDTrialityVaryingImagesR55
import Feit.HomogeneousQuotientSkewWordR8
import Feit.TrialityOriginalDualCycleR51
import Feit.CycleFactorReversalR9

/-! The paired factor reversal in the original Ree application.
The actual corrected D, its Levi M with inclusion ell, and the actual dual
ambient/Levi pair are retained. In the original caller M is E.M and ell is
E.iM ≫ E.iP. The SAME rho=-j fixes zero on all four products. Native primal
predecessor and dual successor cycles become the manuscript's opposite
conventions using only positive forward maps. The varying family is the
SAME image D, reindexed by rho. No Frobenius inverse, actual-model inhabitant,
Taylor series result, regularity or radical comparison is asserted here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeG4OriginalFactorReversalR59
open EvenDTrialityVaryingImagesR55
open HomogeneousQuotientProductNaturalityR8 HomogeneousQuotientFiniteProductR8
open CycleFactorReversalR9 (rho next previous)

variable (k : Type) [Field k] (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private def reversal (X : Grp (Over (Spec (CommRingCat.of k)))) : End (∏ᶜ fun _ : Fin (r+1) => X) :=
  groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (rho r) (fun _ => 𝟙 X)

private theorem reversal_projection (X : Grp (Over (Spec (CommRingCat.of k))))
    (j : Fin (r+1)) :
    reversal k r X ≫ Pi.π (fun _ : Fin (r+1) => X) j =
      Pi.π (fun _ : Fin (r+1) => X) (rho r j) := by
  simp only [reversal, groupMap_projection, Category.comp_id]

private theorem reversal_twice (X : Grp (Over (Spec (CommRingCat.of k)))) :
    reversal k r X ≫ reversal k r X = 𝟙 _ := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, reversal_projection, reversal_projection,
    CycleFactorReversalR9.rho_rho, Category.id_comp]

private theorem reversal_zero (X : Grp (Over (Spec (CommRingCat.of k)))) :
    reversal k r X ≫ Pi.π (fun _ : Fin (r+1) => X) 0 =
      Pi.π (fun _ : Fin (r+1) => X) 0 := by
  rw [reversal_projection, CycleFactorReversalR9.rho_zero]

private theorem previous_rho (j : Fin (r+1)) :
    previous r (rho r j) = rho r (next r j) := by
  have h := congrArg (rho r) (CycleFactorReversalR9.rho_previous_rho r j)
  simpa only [CycleFactorReversalR9.rho_rho] using h

private theorem next_rho (j : Fin (r+1)) :
    next r (rho r j) = rho r (previous r j) := by
  have h := congrArg (rho r) (CycleFactorReversalR9.rho_next_rho r j)
  simpa only [CycleFactorReversalR9.rho_rho] using h

private theorem primal_native (X : Grp (Over (Spec (CommRingCat.of k)))) (psi : End X) :
    SkewGroupSchemeFixedR8.skewEnd X (1 : Aut X) psi (r+1) =
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (previous r) (fun _ => psi) := by
  rw [← HomogeneousQuotientSkewWordR8.groupMap_eq_skew k r X (1 : Aut X) psi]
  apply Pi.hom_ext
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [groupMap_projection, HomogeneousQuotientSkewWordR8.predecessor,
      HomogeneousQuotientSkewWordR8.ambientStep, Fin.cases_zero,
      CycleFactorReversalR9.previous_zero,
      (show (1 : Aut X).inv = 𝟙 X from rfl), Category.comp_id]
  | succ j =>
    simp only [groupMap_projection, HomogeneousQuotientSkewWordR8.predecessor,
      HomogeneousQuotientSkewWordR8.ambientStep, Fin.cases_succ,
      CycleFactorReversalR9.previous_succ]

private theorem dual_native (X : Grp (Over (Spec (CommRingCat.of k)))) (psi : End X) :
    TrialityOriginalDualCycleR51.dualPhi k r X (1 : Aut X) psi =
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (next r) (fun _ => psi) := by
  apply Pi.hom_ext
  intro j
  cases j using Fin.lastCases with
  | last =>
    simp only [TrialityOriginalDualCycleR51.dual_phi_last, groupMap_projection,
      CycleFactorReversalR9.next_last,
      (show (1 : Aut X).hom = 𝟙 X from rfl), Category.comp_id]
  | cast j =>
    simp only [TrialityOriginalDualCycleR51.dual_phi_cast, groupMap_projection,
      CycleFactorReversalR9.next_castSucc]

private theorem primal_square (X : Grp (Over (Spec (CommRingCat.of k)))) (psi : End X) :
    SkewGroupSchemeFixedR8.skewEnd X (1 : Aut X) psi (r+1) ≫ reversal k r X =
      reversal k r X ≫
        groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (next r) (fun _ => psi) := by
  rw [primal_native]
  apply Pi.hom_ext
  intro j
  calc
    _ = Pi.π (fun _ : Fin (r+1) => X) (previous r (rho r j)) ≫ psi := by
      rw [Category.assoc, reversal_projection, groupMap_projection]
    _ = Pi.π (fun _ : Fin (r+1) => X) (rho r (next r j)) ≫ psi := by
      rw [previous_rho]
    _ = _ := by
      rw [Category.assoc, groupMap_projection, ← Category.assoc, reversal_projection]

private theorem dual_square (X : Grp (Over (Spec (CommRingCat.of k)))) (psi : End X) :
    TrialityOriginalDualCycleR51.dualPhi k r X (1 : Aut X) psi ≫ reversal k r X =
      reversal k r X ≫
        groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (previous r) (fun _ => psi) := by
  rw [dual_native]
  apply Pi.hom_ext
  intro j
  calc
    _ = Pi.π (fun _ : Fin (r+1) => X) (next r (rho r j)) ≫ psi := by
      rw [Category.assoc, reversal_projection, groupMap_projection]
    _ = Pi.π (fun _ : Fin (r+1) => X) (rho r (previous r j)) ≫ psi := by
      rw [next_rho]
    _ = _ := by
      rw [Category.assoc, groupMap_projection, ← Category.assoc, reversal_projection]

private theorem family_square (X : Grp (Over (Spec (CommRingCat.of k))))
    (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k)))) (i : ∀ j, H j ⟶ X) :
    inclusion k (Fin (r+1)) (fun _ => X) H i ≫ reversal k r X =
      groupMap k (Fin (r+1)) H (fun j => H (rho r j)) (rho r) (fun j => 𝟙 (H (rho r j))) ≫
        inclusion k (Fin (r+1)) (fun _ => X) (fun j => H (rho r j)) (fun j => i (rho r j)) := by
  exact inclusion_square k (Fin (r+1)) (fun _ => X) H (fun _ => X)
    (fun j => H (rho r j)) i (fun j => i (rho r j)) (rho r)
    (fun _ => 𝟙 X) (fun j => 𝟙 (H (rho r j))) (by
      intro j
      simp only [Category.comp_id, Category.id_comp])

variable (D : Data k)
  (M Gstar Lstar : Grp (Over (Spec (CommRingCat.of k))))

/-- The same involution on actual primal/dual ambient and Levi products. -/
theorem original_involutions :
    let R := fun X : Grp (Over (Spec (CommRingCat.of k))) =>
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (rho r) (fun _ => 𝟙 X)
    (R D.G ≫ R D.G = 𝟙 _) ∧ (R M ≫ R M = 𝟙 _) ∧
      (R Gstar ≫ R Gstar = 𝟙 _) ∧ (R Lstar ≫ R Lstar = 𝟙 _) := by
  exact ⟨reversal_twice k r D.G, reversal_twice k r M,
    reversal_twice k r Gstar, reversal_twice k r Lstar⟩

/-- Reversal fixes factor zero before any point or character is chosen. -/
theorem original_zero_projections :
    let R := fun X : Grp (Over (Spec (CommRingCat.of k))) =>
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (rho r) (fun _ => 𝟙 X)
    (R D.G ≫ Pi.π (fun _ : Fin (r+1) => D.G) 0 = Pi.π (fun _ : Fin (r+1) => D.G) 0) ∧
    (R M ≫ Pi.π (fun _ : Fin (r+1) => M) 0 = Pi.π (fun _ : Fin (r+1) => M) 0) ∧
    (R Gstar ≫ Pi.π (fun _ : Fin (r+1) => Gstar) 0 = Pi.π (fun _ : Fin (r+1) => Gstar) 0) ∧
    (R Lstar ≫ Pi.π (fun _ : Fin (r+1) => Lstar) 0 = Pi.π (fun _ : Fin (r+1) => Lstar) 0) := by
  exact ⟨reversal_zero k r D.G, reversal_zero k r M,
    reversal_zero k r Gstar, reversal_zero k r Lstar⟩

/-- All four positive maps have their actual paired manuscript ordering. -/
theorem original_step_squares (psiL : End M) (psiGstar : End Gstar) (psiLstar : End Lstar) :
    let R := fun X : Grp (Over (Spec (CommRingCat.of k))) =>
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (rho r) (fun _ => 𝟙 X)
    let nextMap := fun (X : Grp (Over (Spec (CommRingCat.of k)))) (psi : End X) =>
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (next r) (fun _ => psi)
    let previousMap := fun (X : Grp (Over (Spec (CommRingCat.of k)))) (psi : End X) =>
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (previous r) (fun _ => psi)
    (SkewGroupSchemeFixedR8.skewEnd D.G (1 : Aut D.G) D.psi (r+1) ≫ R D.G =
      R D.G ≫ nextMap D.G D.psi) ∧
    (SkewGroupSchemeFixedR8.skewEnd M (1 : Aut M) psiL (r+1) ≫ R M =
      R M ≫ nextMap M psiL) ∧
    (TrialityOriginalDualCycleR51.dualPhi k r Gstar (1 : Aut Gstar) psiGstar ≫ R Gstar =
      R Gstar ≫ previousMap Gstar psiGstar) ∧
    (TrialityOriginalDualCycleR51.dualPhi k r Lstar (1 : Aut Lstar) psiLstar ≫ R Lstar =
      R Lstar ≫ previousMap Lstar psiLstar) := by
  exact ⟨primal_square k r D.G D.psi, primal_square k r M psiL,
    dual_square k r Gstar psiGstar, dual_square k r Lstar psiLstar⟩

/-- The original ambient/Levi inclusion squares use the same factor labels. -/
theorem original_levi_squares (ell : M ⟶ D.G) (iLstar : Lstar ⟶ Gstar) :
    let R := fun X : Grp (Over (Spec (CommRingCat.of k))) =>
      groupMap k (Fin (r+1)) (fun _ => X) (fun _ => X) (rho r) (fun _ => 𝟙 X)
    (inclusion k (Fin (r+1)) (fun _ => D.G) (fun _ => M) (fun _ => ell) ≫ R D.G =
      R M ≫ inclusion k (Fin (r+1)) (fun _ => D.G) (fun _ => M) (fun _ => ell)) ∧
    (inclusion k (Fin (r+1)) (fun _ => Gstar) (fun _ => Lstar) (fun _ => iLstar) ≫ R Gstar =
      R Lstar ≫ inclusion k (Fin (r+1)) (fun _ => Gstar) (fun _ => Lstar) (fun _ => iLstar)) := by
  exact ⟨family_square k r D.G (fun _ => M) (fun _ => ell),
    family_square k r Gstar (fun _ => Lstar) (fun _ => iLstar)⟩

/-- The varying radical remains the same image D, with index rho(j). -/
theorem original_image_square :
    let H := fun j : Fin (r+1) => (image D j.val).J
    let i := fun j : Fin (r+1) => (image D j.val).j
    inclusion k (Fin (r+1)) (fun _ => D.G) H i ≫
      groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G) (rho r) (fun _ => 𝟙 D.G) =
      groupMap k (Fin (r+1)) H (fun j => H (rho r j)) (rho r) (fun j => 𝟙 (H (rho r j))) ≫
        inclusion k (Fin (r+1)) (fun _ => D.G) (fun j => H (rho r j)) (fun j => i (rho r j)) := by
  exact family_square k r D.G (fun j : Fin (r+1) => (image D j.val).J)
    (fun j : Fin (r+1) => (image D j.val).j)

end Feit.ReeG4OriginalFactorReversalR59
