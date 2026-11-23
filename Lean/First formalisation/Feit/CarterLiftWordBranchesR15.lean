import Feit.CarterLiftCompositionR15
import Feit.CarterGalleryBranchesR15

/-! The actual lifted finite wall word has the original quotient prefixes.
The geometric length alternatives give raw additive or inverse-factor values
on the SAME original induced vector. The reverse scalar is not asserted here. -/
noncomputable section
namespace Feit.CarterLiftWordBranchesR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterThetaWordInductionR14 CarterGalleryBranchesR15
open CarterLiftCompositionR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem lift_prefix_quotient (n : ℕ → D.W) (k : ℕ) :
    QuotientGroup.mk' (D.B.subgroupOf D.N)
        (representativeWord (fun j => C.lift (n j)) k) =
      representativeWord n k := by
  induction k with
  | zero => simp only [representativeWord, map_one]
  | succ k ih =>
    change QuotientGroup.mk' (D.B.subgroupOf D.N)
        (C.lift (n k) * representativeWord (fun j => C.lift (n j)) k) =
      n k * representativeWord n k
    rw [map_mul, C.lift_quotient, ih]

theorem lift_prefix_coe (n : ℕ → D.W) (k : ℕ) :
    ((representativeWord (fun j => C.lift (n j)) k : D.N) : G) =
      representativeWord (fun j => (C.lift (n j) : G)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (C.lift (n k) : G) *
        ((representativeWord (fun j => C.lift (n j)) k : D.N) : G) =
      (C.lift (n k) : G) * representativeWord (fun j => (C.lift (n j) : G)) k
    rw [ih]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C) (hG1 : FullToReducedGeometry C)
  (hG2 : AdditiveRootProduct C)

include hBN hroot hG1 hG2 in
theorem raw_branch (longest : StandardLongestChoices C)
    (L J : Finset I) (hL : L ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C longest (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (v : D.W) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo L hL rho) (j : Fin k) :
    (C.coxeter.length (n j * (representativeWord n j * v)) =
        C.coxeter.length (n j) + C.coxeter.length (representativeWord n j * v) ∧
      theta (K := ℂ) (C.radical b (S (j + 1))) (C.lift (n j) : G)
          (theta (K := ℂ) (C.radical b (S j))
            ((representativeWord (fun i => C.lift (n i)) j * m : D.N) : G) f.val) =
        theta (K := ℂ) (C.radical b (S (j + 1)))
          ((C.lift (n j) * (representativeWord (fun i => C.lift (n i)) j * m) : D.N) : G)
          f.val) ∨
    (C.coxeter.length (representativeWord n j * v) =
        C.coxeter.length (n j) + C.coxeter.length (n j * (representativeWord n j * v)) ∧
      theta (K := ℂ) (C.radical b (S j))
          ((representativeWord (fun i => C.lift (n i)) j * m : D.N) : G) f.val =
        theta (K := ℂ) (C.radical b (S j)) (C.lift (n j) : G)⁻¹
          (theta (K := ℂ) (C.radical b (S (j + 1)))
            ((C.lift (n j) * (representativeWord (fun i => C.lift (n i)) j * m) : D.N) : G)
            f.val)) := by
  have himage : C.imageSimple (representativeWord n j * v) L = S j := by
    rw [CarterAdditiveGalleryR15.imageSimple_mul, hv]
    exact imageSimple_prefix C J k n S hS0
      (fun i hi => (hstep ⟨i, hi⟩).2.2.2) j (Nat.le_of_lt j.isLt)
  have hprefix : QuotientGroup.mk' (D.B.subgroupOf D.N)
      (representativeWord (fun i => C.lift (n i)) j * m) =
        representativeWord n j * v := by
    rw [map_mul, lift_prefix_quotient, hm]
  have hwall : C.imageSimple (n j) (S j) = S (j + 1) := (hstep j).2.2.2.symm
  rcases length_branch C longest L J hL k n a S hS0 hsub hstep v hv j with
    ⟨_, hlen⟩ | ⟨_, hlen⟩
  · exact Or.inl ⟨hlen, full_comp_lifts C hBN hroot hgeo hG1 hG2
      L (S j) (S (j + 1)) hL (hsub j (Nat.le_of_lt j.isLt))
      (hsub (j + 1) j.isLt) (n j) (representativeWord n j * v) himage hwall hlen
      (C.lift (n j)) (representativeWord (fun i => C.lift (n i)) j * m)
      (C.lift_quotient (n j)) hprefix rho f⟩
  · exact Or.inr ⟨hlen, full_factor_lifts C hBN hroot hgeo hG1 hG2
      L (S j) (S (j + 1)) hL (hsub j (Nat.le_of_lt j.isLt))
      (hsub (j + 1) j.isLt) (n j) (representativeWord n j * v) himage hwall hlen
      (C.lift (n j)) (representativeWord (fun i => C.lift (n i)) j * m)
      (C.lift_quotient (n j)) hprefix rho f⟩

end Feit.CarterLiftWordBranchesR15
