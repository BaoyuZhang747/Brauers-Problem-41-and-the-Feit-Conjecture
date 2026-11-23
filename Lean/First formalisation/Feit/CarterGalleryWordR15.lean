import Feit.CarterAdditiveGalleryR15
import Feit.CarterGalleryCancellationR14

/-! Extract literal finite prefixes from the constructed additive gallery.
The same original wall, simple root and moving simple subset are retained at
every index. No finite gallery or normalized operator identity is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGalleryWordR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterAdditiveGalleryR15 CarterThetaWordInductionR14

def prepend {A : Type*} (x : A) (f : ℕ → A) : ℕ → A
  | 0 => x
  | j + 1 => f j

theorem representativeWord_prepend {W : Type*} [Group W]
    (t : W) (n : ℕ → W) (k : ℕ) :
    representativeWord (prepend t n) (k + 1) = representativeWord n k * t := by
  induction k with
  | zero => simp only [representativeWord, prepend, mul_one, one_mul]
  | succ k ih =>
    change n k * representativeWord (prepend t n) (k + 1) =
      (n k * representativeWord n k) * t
    rw [ih, mul_assoc]

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_word_of_gallery (longest : StandardLongestChoices C)
    {J K : Finset I} {w : D.W} (hg : AdditiveGallery C longest J K w) :
    ∃ (k : ℕ) (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I),
      S 0 = J ∧ S k = K ∧ representativeWord n k = w ∧
      C.coxeter.length w = ∑ j ∈ Finset.range k, C.coxeter.length (n j) ∧
      (∀ j ≤ k, S j ⊆ b.support) ∧
      ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
        n j = standardWall C longest (S j) (a j) ∧
        S (j + 1) = C.imageSimple (n j) (S j) := by
  induction hg with
  | nil J hJ =>
    refine ⟨0, fun _ => 1, Fin.elim0, fun _ => J, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Finset.range_zero, Finset.sum_empty, C.coxeter.length_one]
    · intro j hj
      exact hJ
    · intro j
      exact Fin.elim0 j
  | cons J K hJ a ha haJ w tail hadd ih =>
    obtain ⟨k, n, a₀, S, hS0, hSk, hprod, hlen, hsub, hstep⟩ := ih
    let t := standardWall C longest J a
    let n' := prepend t n
    let S' := prepend J S
    let a' : Fin (k + 1) → I := Fin.cases a a₀
    refine ⟨k + 1, n', a', S', rfl, hSk, ?_, ?_, ?_, ?_⟩
    · change representativeWord (prepend t n) (k + 1) = w * t
      rw [representativeWord_prepend, hprod]
    · rw [hadd, hlen, Finset.sum_range_succ']
      rfl
    · intro j hj
      cases j with
      | zero => exact hJ
      | succ j => exact hsub j (Nat.le_of_succ_le_succ hj)
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change a ∈ b.support ∧ a ∉ J ∧ t = standardWall C longest J a ∧
          S 0 = C.imageSimple t J
        exact ⟨ha, haJ, rfl, hS0⟩
      · simpa only [a', S', n', Fin.cases_succ, Fin.val_succ, prepend] using hstep i

theorem exists_word (longest : StandardLongestChoices C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    ∃ (k : ℕ) (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I),
      S 0 = J ∧ S k = K ∧ representativeWord n k = w ∧
      C.coxeter.length w = ∑ j ∈ Finset.range k, C.coxeter.length (n j) ∧
      (∀ j ≤ k, S j ⊆ b.support) ∧
      ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
        n j = standardWall C longest (S j) (a j) ∧
        S (j + 1) = C.imageSimple (n j) (S j) :=
  exists_word_of_gallery C longest (additiveGallery C longest J K hJ hK w himage)

end Feit.CarterGalleryWordR15
