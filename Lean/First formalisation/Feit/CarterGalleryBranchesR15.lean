import Feit.CarterGalleryWordR15

/-! Actual prefix images and length/sign alternatives for the constructed
relative-wall word. Gamma covariance and the original no-negative-overlap
condition remain explicit until supplied by the moving-pair construction. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGalleryBranchesR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterAdditiveGalleryR15 CarterThetaWordInductionR14
open CarterRelativeWallLengthR15 RootCoxeterLengthR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem imageSimple_prefix (J : Finset I) (k : ℕ)
    (n : ℕ → D.W) (S : ℕ → Finset I) (hS0 : S 0 = J)
    (hstep : ∀ j < k, S (j + 1) = C.imageSimple (n j) (S j)) :
    ∀ j ≤ k, C.imageSimple (representativeWord n j) J = S j := by
  intro j
  induction j with
  | zero =>
    intro hj
    simpa [representativeWord, RootCoordinates.imageSimple, RootCoordinates.act]
      using hS0.symm
  | succ j ih =>
    intro hj
    rw [representativeWord, imageSimple_mul, ih (Nat.le_of_succ_le hj)]
    exact (hstep j hj).symm

theorem length_branch (longest : StandardLongestChoices C)
    (L J : Finset I) (hL : L ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C longest (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (v : D.W) (hv : C.imageSimple v L = J) (j : Fin k) :
    (b.IsPos (C.act (representativeWord n j * v)⁻¹ (a j)) ∧
      C.coxeter.length (n j * (representativeWord n j * v)) =
        C.coxeter.length (n j) + C.coxeter.length (representativeWord n j * v)) ∨
    (¬ b.IsPos (C.act (representativeWord n j * v)⁻¹ (a j)) ∧
      C.coxeter.length (representativeWord n j * v) =
        C.coxeter.length (n j) + C.coxeter.length (n j * (representativeWord n j * v))) := by
  have himage : C.imageSimple (representativeWord n j * v) L = S j := by
    rw [imageSimple_mul, hv]
    exact imageSimple_prefix C J k n S hS0
      (fun i hi => (hstep ⟨i, hi⟩).2.2.2) j (Nat.le_of_lt j.isLt)
  obtain ⟨ha, haS, hn, _⟩ := hstep j
  by_cases hp : b.IsPos (C.act (representativeWord n j * v)⁻¹ (a j))
  · refine Or.inl ⟨hp, ?_⟩
    rw [hn]
    exact length_wall_mul_of_positive C longest L (S j) hL
      (hsub j (Nat.le_of_lt j.isLt)) _ himage (a j) ha haS hp
  · refine Or.inr ⟨hp, ?_⟩
    rw [hn]
    have hh := length_wall_mul_add_of_negative C longest L (S j) hL
      (hsub j (Nat.le_of_lt j.isLt)) _ himage (a j) ha haS hp
    exact hh.symm.trans (Nat.add_comm _ _)

theorem wall_branch (longest : StandardLongestChoices C)
    (L J : Finset I) (hL : L ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C longest (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (htotal : C.coxeter.length (representativeWord n k) =
      ∑ i ∈ Finset.range k, C.coxeter.length (n i))
    (v : D.W) (hv : C.imageSimple v L = J)
    (Gamma GammaV : Set I) (GammaCurrent : Fin k → Set I)
    (hcov : ∀ i, C.act v i ∈ GammaV ↔ i ∈ Gamma)
    (hcurrent : ∀ (j : Fin k) i,
      C.act (representativeWord n j * v) i ∈ GammaCurrent j ↔ i ∈ Gamma)
    (hno : ∀ beta ∈ GammaV, b.IsPos beta →
      ¬ b.IsPos (C.act (representativeWord n k) beta) → b.IsPos (C.act v⁻¹ beta))
    (j : Fin k) :
    (b.IsPos (C.act (representativeWord n j * v)⁻¹ (a j)) ∧
      C.coxeter.length (n j * (representativeWord n j * v)) =
        C.coxeter.length (n j) + C.coxeter.length (representativeWord n j * v)) ∨
    (¬ b.IsPos (C.act (representativeWord n j * v)⁻¹ (a j)) ∧
      C.coxeter.length (representativeWord n j * v) =
        C.coxeter.length (n j) + C.coxeter.length (n j * (representativeWord n j * v)) ∧
      C.act (representativeWord n j * v)⁻¹ (a j) ∉ Gamma ∧ a j ∉ GammaCurrent j) := by
  rcases length_branch C longest L J hL k n a S hS0 hsub hstep v hv j with
    ⟨hp, hlen⟩ | ⟨hn, hlen⟩
  · exact Or.inl ⟨hp, hlen⟩
  · have hpos : ∀ i : Fin k, b.IsPos (a i) :=
      fun i => b.isPos_of_mem_support (hstep i).1
    have hwall : ∀ i : Fin k, ¬ b.IsPos (rootAction P C.rootWeyl (n i) (a i)) := by
      intro i
      change ¬ b.IsPos (C.act (n i) (a i))
      rw [(hstep i).2.2.1]
      exact CarterRelativeWallSignR15.standardWall_negative C longest (S i)
        (hsub i (Nat.le_of_lt i.isLt)) (a i) (hstep i).1 (hstep i).2.1
    have hout := CarterGalleryCancellationR14.negative_branch P b C.coxeter C.rootWeyl
      C.simple_compat n k htotal a hpos hwall v Gamma GammaV GammaCurrent
      hcov hcurrent hno j hn
    exact Or.inr ⟨hn, hlen, hout⟩

end Feit.CarterGalleryBranchesR15
