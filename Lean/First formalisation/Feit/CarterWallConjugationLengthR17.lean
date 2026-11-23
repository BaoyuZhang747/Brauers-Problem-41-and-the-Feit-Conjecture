import Feit.CarterWallDescentSignR17
import Feit.CarterAdditiveGalleryR15
import Feit.CarterOffGammaRawReverseR15

/-! Two genuine relative-wall descents shorten an admissible wall by twice
the length of the conjugating wall. The latter wall need not be an involution. -/
noncomputable section
open scoped Classical
namespace Feit.CarterWallConjugationLengthR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterRelativeWallLengthR15
open CarterAdditiveGalleryR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem length_conjugate_add (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support) (a beta : I)
    (haJ : a ∉ J) (hadapted : insert a J ⊆ base.support)
    (hapos : b.IsPos a) (hanot : a ∉ b.support)
    (hstable : C.imageSimple (wall C longest base J a) J = J)
    (hsquare : (wall C longest base J a) ^ 2 = 1)
    (hbeta : beta ∈ b.support) (hbetaJ : beta ∉ J)
    (hneg : ¬ b.IsPos (C.act (wall C longest base J a)⁻¹ beta)) :
    let w := wall C longest base J a
    let t := wall C longest b J beta
    C.coxeter.length (t * w * t⁻¹) + 2 * C.coxeter.length t = C.coxeter.length w ∧
      0 < C.coxeter.length t := by
  let w := wall C longest base J a
  let t := wall C longest b J beta
  let K := C.imageSimple t J
  change C.coxeter.length (t * w * t⁻¹) + 2 * C.coxeter.length t =
    C.coxeter.length w ∧ 0 < C.coxeter.length t
  have hi : w⁻¹ = w := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsquare)
  change ¬ b.IsPos (C.act w⁻¹ beta) at hneg
  have hfirst := length_wall_mul_add_of_negative C (standardLongest C longest)
    J J hJ hJ w hstable beta hbeta hbetaJ hneg
  change C.coxeter.length (t * w) + C.coxeter.length t = C.coxeter.length w at hfirst
  have hsecondNeg : ¬ b.IsPos (C.act (t * w) beta) :=
    CarterWallDescentSignR17.double_wall_negative C longest base J hJ a beta
      haJ hadapted hapos hanot hbeta hbetaJ (by simpa only [hi] using hneg)
  have hK : K ⊆ b.support :=
    CarterLongestSimpleImageR15.standardWall_imageSimple_subset C
      (standardLongest C longest) J hJ beta hbeta
  have hforward : C.imageSimple (t * w) J = K := by
    rw [imageSimple_mul, hstable]
  have hback : C.imageSimple (t * w)⁻¹ K = J := by
    rw [← hforward]
    exact imageSimple_inv C (t * w) J
  have hsecond := length_wall_mul_add_of_negative C (standardLongest C longest)
    K J hK hJ (t * w)⁻¹ hback beta hbeta hbetaJ
      (by simpa only [inv_inv] using hsecondNeg)
  change C.coxeter.length (t * (t * w)⁻¹) + C.coxeter.length t =
    C.coxeter.length (t * w)⁻¹ at hsecond
  have hlength : C.coxeter.length (t * (t * w)⁻¹) =
      C.coxeter.length (t * w * t⁻¹) := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using
      C.coxeter.length_inv (t * w * t⁻¹)
  rw [hlength, C.coxeter.length_inv] at hsecond
  have htne : t ≠ 1 := by
    intro ht
    have hn := CarterRelativeWallSignR15.standardWall_negative C
      (standardLongest C longest) J hJ beta hbeta hbetaJ
    change ¬ b.IsPos (C.act t beta) at hn
    apply hn
    simpa [ht, RootCoordinates.act] using b.isPos_of_mem_support hbeta
  have htpos : 0 < C.coxeter.length t := Nat.pos_of_ne_zero
    (fun hz => htne (C.coxeter.length_eq_zero_iff.mp hz))
  exact ⟨by omega, htpos⟩

end Feit.CarterWallConjugationLengthR17
