import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.NormNum

/-! Restriction of the SAME E7 central isogeny to the actual D4 derived Levi.
The coordinate is the seventh SIMPLE-COROOT-BASIS coordinate of the simply
connected torus, equivalently its fundamental-weight character. It is NOT the
root character alpha7, which is trivial on the central point. The original
torus/Levi identification supplies coordinate 1 on the derived Levi and the
coefficient 3 of 2 eta supplies (-1)^3 on its central kernel point. These precise
geometric identifications remain inputs; no scheme or rational-point
surjectivity is inferred from this group-level restriction. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalD4RestrictionR57

variable {U G K : Type*} [Group U] [Group G] [Field K]

/-- The actual seventh torus coordinate excludes this same central point. -/
theorem kernelPoint_not_mem
    (T L : Subgroup U) (coordinate : T →* Kˣ) (z : T)
    (hcoordinate : coordinate z = (-1 : Kˣ)^3) (hodd : (2 : K) ≠ 0)
    (hLevi : ∀ t : T, (t : U) ∈ L → coordinate t = 1) :
    (z : U) ∉ L := by
  intro hz
  have hu : (-1 : Kˣ)^3 = 1 := hcoordinate.symm.trans (hLevi z hz)
  have hneg : (-1 : K) = 1 := by
    simpa [pow_succ] using congrArg (fun u : Kˣ => (u : K)) hu
  apply hodd
  calc
    (2 : K) = (1 : K) + 1 := by norm_num
    _ = (-1 : K) + 1 := congrArg (fun a : K => a + 1) hneg.symm
    _ = 0 := neg_add_cancel 1

/-- The actual two-point kernel and coordinate exclusion give injectivity on
the original derived Levi, without assuming that restriction's injectivity. -/
theorem restriction_injective
    (T L : Subgroup U) (coordinate : T →* Kˣ) (z : T)
    (hcoordinate : coordinate z = (-1 : Kˣ)^3) (hodd : (2 : K) ≠ 0)
    (hLevi : ∀ t : T, (t : U) ∈ L → coordinate t = 1)
    (pi : U →* G) (hkernel : ∀ x : U, pi x = 1 → x = 1 ∨ x = (z : U)) :
    Function.Injective (pi.comp L.subtype) := by
  apply (pi.comp L.subtype).ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have hp : pi (x : U) = 1 := hx
  rcases hkernel (x : U) hp with he | he
  · exact Subgroup.mem_bot.mpr (Subtype.ext he)
  · exact False.elim
      (kernelPoint_not_mem T L coordinate z hcoordinate hodd hLevi (he ▸ x.property))

/-- The original derived Levi is identified with the literal image of the
same central-isogeny restriction; no independently chosen image model is used. -/
def imageEquiv
    (T L : Subgroup U) (coordinate : T →* Kˣ) (z : T)
    (hcoordinate : coordinate z = (-1 : Kˣ)^3) (hodd : (2 : K) ≠ 0)
    (hLevi : ∀ t : T, (t : U) ∈ L → coordinate t = 1)
    (pi : U →* G) (hkernel : ∀ x : U, pi x = 1 → x = 1 ∨ x = (z : U)) :
    L ≃* (pi.comp L.subtype).range :=
  MonoidHom.ofInjective
    (restriction_injective T L coordinate z hcoordinate hodd hLevi pi hkernel)

/-- The constructed equivalence has exactly the original isogeny's values. -/
theorem imageEquiv_apply
    (T L : Subgroup U) (coordinate : T →* Kˣ) (z : T)
    (hcoordinate : coordinate z = (-1 : Kˣ)^3) (hodd : (2 : K) ≠ 0)
    (hLevi : ∀ t : T, (t : U) ∈ L → coordinate t = 1)
    (pi : U →* G) (hkernel : ∀ x : U, pi x = 1 → x = 1 ∨ x = (z : U))
    (x : L) :
    (imageEquiv T L coordinate z hcoordinate hodd hLevi pi hkernel x : G) =
      pi (x : U) := rfl

end Feit.E7A1D6OriginalD4RestrictionR57
