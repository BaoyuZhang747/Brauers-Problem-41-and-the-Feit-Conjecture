import Feit.CarterRelativeWallLengthR15
import Feit.CarterRelativeWallDescentR15
import Feit.CarterLongestSimpleImageR15
import Feit.CarterLongestConjugationR15

/-! An actual finite additive relative-wall gallery is constructed by induction
on original Coxeter length. The first wall is chosen at the source subset by
applying genuine left descent to the inverse transporter. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdditiveGalleryR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeWallLengthR15 CarterRelativeWallDescentR15
open CarterRelativeWallSignR15 CarterLongestSimpleImageR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem imageSimple_mul (u v : D.W) (J : Finset I) :
    C.imageSimple (u * v) J = C.imageSimple u (C.imageSimple v J) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    refine Finset.mem_map.mpr ⟨C.act v i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    simp [RootCoordinates.act]
  · intro ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨i, hi, by simp [RootCoordinates.act]⟩

/-- A result certificate built from actual original relative walls. It is not
an input to the existence theorem below or a normalized operator premise. -/
inductive AdditiveGallery (longest : StandardLongestChoices C) :
    Finset I → Finset I → D.W → Prop
  | nil (J : Finset I) (hJ : J ⊆ b.support) : AdditiveGallery longest J J 1
  | cons (J K : Finset I) (hJ : J ⊆ b.support) (a : I)
      (ha : a ∈ b.support) (haJ : a ∉ J) (w : D.W)
      (tail : AdditiveGallery longest
        (C.imageSimple (standardWall C longest J a) J) K w)
      (length_eq : C.coxeter.length (w * standardWall C longest J a) =
        C.coxeter.length w + C.coxeter.length (standardWall C longest J a)) :
      AdditiveGallery longest J K (w * standardWall C longest J a)

theorem additiveGallery (longest : StandardLongestChoices C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    AdditiveGallery C longest J K w := by
  have aux : ∀ n : ℕ, ∀ w : D.W, C.coxeter.length w = n →
      ∀ J K : Finset I, J ⊆ b.support → K ⊆ b.support →
      C.imageSimple w J = K → AdditiveGallery C longest J K w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hn J K hJ hK himage
      by_cases hw : w = 1
      · subst w
        have hJK : J = K := by
          simpa [RootCoordinates.imageSimple, RootCoordinates.act] using himage
        rw [← hJK]
        exact AdditiveGallery.nil (C := C) (longest := longest) J hJ
      have hinv : C.imageSimple w⁻¹ K = J := by
        rw [← himage]
        exact CarterLongestConjugationR15.imageSimple_inv C w J
      obtain ⟨a, ha, haJ, hneg⟩ := exists_outside_descent C K J hK w⁻¹
        (_root_.inv_ne_one.mpr hw) hinv
      let t := standardWall C longest J a
      let J₁ := C.imageSimple t J
      let w₁ := w * t⁻¹
      have hJ₁ : J₁ ⊆ b.support :=
        standardWall_imageSimple_subset C longest J hJ a ha
      have hlength := length_wall_mul_add_of_negative C longest K J hK hJ
        w⁻¹ hinv a ha haJ hneg
      have hinvlength : C.coxeter.length (t * w⁻¹) = C.coxeter.length w₁ := by
        simpa only [w₁, mul_inv_rev, inv_inv] using C.coxeter.length_inv w₁
      change C.coxeter.length (t * w⁻¹) + C.coxeter.length t =
        C.coxeter.length w⁻¹ at hlength
      rw [hinvlength, C.coxeter.length_inv] at hlength
      have htne : t ≠ 1 := by
        intro ht
        have hnot := standardWall_negative C longest J hJ a ha haJ
        change ¬ b.IsPos (C.act t a) at hnot
        apply hnot
        simpa [ht, RootCoordinates.act] using b.isPos_of_mem_support ha
      have htpos : 0 < C.coxeter.length t := Nat.pos_of_ne_zero
        (fun hz => htne (C.coxeter.length_eq_zero_iff.mp hz))
      have hlt : C.coxeter.length w₁ < n := by omega
      have hprod : w₁ * t = w := by simp only [w₁, inv_mul_cancel_right]
      have hmap : C.imageSimple w₁ J₁ = K := by
        change C.imageSimple w₁ (C.imageSimple t J) = K
        rw [← imageSimple_mul, hprod]
        exact himage
      have htail := ih (C.coxeter.length w₁) hlt w₁ rfl J₁ K hJ₁ hK hmap
      have hadd : C.coxeter.length (w₁ * t) =
          C.coxeter.length w₁ + C.coxeter.length t := by
        rw [hprod]
        exact hlength.symm
      have hg : AdditiveGallery C longest J K (w₁ * t) :=
        AdditiveGallery.cons J K hJ a ha haJ w₁ htail hadd
      simpa only [hprod] using hg
  exact aux (C.coxeter.length w) w rfl J K hJ hK himage

end Feit.CarterAdditiveGalleryR15
