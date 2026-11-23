import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.Basic

/-
The original E6Q2-COMP4 half-power inference at manuscript e6_two.tex190-196.
The four complete arrays below are the pinned CTblLib1.3.11 table2.2E6(2).2
power maps and the single normal-cover inclusion fusion2.2E6(2)->2.2E6(2).2.
Their numeric interpretation on the actual Baby Monster centralizer is a
precise reference boundary, distinct from extension recognition alone.
The SAME selected class/order data are the inherited COMP3 prerequisite.
No half-power inequality, cyclic-intersection or matched-pair outcome is an input.
-/
namespace Feit.E6TwoOriginalCOMP4HalfPowersR69

def extensionPowerTwoData : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 8, 8, 10, 10, 12, 12, 3, 3, 3,
   3, 5, 5, 6, 3, 5, 5, 5, 5, 6, 7, 7, 5, 7, 7, 32,
   32, 8, 8, 10, 10, 8, 8, 12, 12, 10, 10, 8, 12, 12, 10, 10,
   12, 12, 51, 51, 53, 53, 14, 16, 16, 17, 17, 18, 18, 20, 21, 24,
   24, 26, 24, 24, 26, 27, 31, 31, 73, 73, 75, 75, 32, 32, 32, 32,
   81, 81, 34, 40, 36, 36, 34, 40, 36, 36, 38, 38, 39, 45, 45, 46,
   38, 38, 38, 40, 42, 42, 47, 47, 49, 49, 50, 50, 45, 45, 46, 49,
   49, 114, 114, 51, 51, 53, 53, 120, 120, 122, 122, 59, 59, 64, 64, 66,
   67, 67, 69, 132, 132, 134, 134, 73, 73, 75, 75, 73, 73, 142, 142, 77,
   77, 79, 79, 148, 148, 150, 150, 81, 81, 89, 89, 85, 85, 87, 91, 91,
   93, 116, 116, 117, 118, 118, 120, 120, 122, 122, 171, 171, 173, 173, 1, 1,
   1, 1, 5, 5, 5, 5, 3, 3, 5, 5, 5, 5, 7, 7, 8, 8,
   10, 10, 8, 8, 12, 12, 10, 10, 12, 12, 19, 14, 14, 24, 24, 16,
   16, 19, 24, 24, 18, 18, 24, 24, 25, 27, 27, 31, 32, 32, 32, 32,
   38, 38, 42, 42, 42, 42, 45, 45, 38, 38, 36, 36, 38, 38, 42, 42,
   40, 40, 45, 45, 42, 42, 49, 49, 51, 51, 53, 53, 53, 53, 58, 58,
   58, 64, 64, 67, 67, 73, 73, 75, 75, 75, 75, 79, 79, 79, 79, 95,
   83, 83, 85, 85, 92, 91, 91, 89, 89, 95, 109, 109, 110, 110, 103, 103,
   114, 114, 116, 116, 118, 118, 120, 120, 122, 122, 122, 122, 124, 124, 132, 132,
   134, 134, 140, 140, 144, 144, 148, 148, 150, 150, 158, 158, 163, 163, 167, 167]

def extensionPowerSevenData : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 1, 2, 1, 2, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
   113, 114, 115, 5, 6, 3, 4, 120, 121, 122, 123, 124, 125, 126, 127, 128,
   129, 130, 131, 134, 135, 132, 133, 136, 137, 138, 139, 140, 141, 142, 143, 144,
   145, 146, 147, 10, 11, 8, 9, 152, 153, 154, 155, 156, 157, 158, 159, 160,
   161, 18, 19, 20, 14, 15, 167, 168, 169, 170, 171, 172, 32, 33, 175, 176,
   177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
   193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
   209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 175, 176, 175, 176, 177, 178, 256, 255,
   257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288,
   289, 290, 181, 182, 183, 184, 295, 296, 297, 298, 299, 300, 302, 301, 305, 306,
   303, 304, 307, 308, 309, 310, 193, 194, 191, 192, 316, 315, 203, 203, 319, 320]

def extensionPowerSeventeenData : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113,
   112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
   129, 130, 131, 1, 2, 1, 2, 136, 137, 138, 139, 140, 141, 142, 143, 144,
   145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176,
   177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
   193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
   209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
   257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 286, 285, 287, 288,
   289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 175, 176,
   175, 176, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 318, 317, 319, 320]

def coverFusionData : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 20, 21, 22, 23, 24, 25, 26, 26, 27, 28, 29, 30,
   31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
   62, 63, 64, 65, 66, 66, 67, 68, 69, 69, 70, 71, 72, 73, 74, 75,
   76, 77, 78, 79, 80, 81, 82, 81, 82, 83, 84, 85, 86, 87, 88, 88,
   89, 90, 91, 92, 93, 93, 94, 95, 96, 96, 97, 98, 99, 100, 101, 102,
   103, 104, 105, 106, 107, 108, 107, 108, 109, 110, 111, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 125, 126, 127, 128, 128, 129,
   130, 131, 131, 132, 133, 134, 135, 136, 137, 136, 137, 138, 139, 140, 141, 142,
   143, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 152, 153, 154,
   155, 156, 157, 158, 159, 160, 161, 161, 162, 163, 164, 164, 165, 166, 167, 168,
   169, 170, 171, 172, 171, 172, 173, 174, 173, 174]

/-- GAP class labels are positive and one-based. No claim is made at label zero. -/
def extensionPowerTwo (c : ℕ) : ℕ := extensionPowerTwoData.getD (c - 1) 0
def extensionPowerSeven (c : ℕ) : ℕ := extensionPowerSevenData.getD (c - 1) 0
def extensionPowerSeventeen (c : ℕ) : ℕ := extensionPowerSeventeenData.getD (c - 1) 0
def coverFusion (c : ℕ) : ℕ := coverFusionData.getD (c - 1) 0

/-- The actual conjugacy-class quotient followed by its fixed published chart. -/
def classLabel {H : Type*} [Group H] {n : ℕ}
    (chart : ConjClasses H ≃ Fin n) (x : H) : ℕ :=
  (chart (ConjClasses.mk x)).val + 1

private theorem powerTwo_291 : extensionPowerTwo 291 = 116 := by rfl
private theorem powerSeven_116 : extensionPowerSeven 116 = 5 := by rfl
private theorem powerSeventeen_303 : extensionPowerSeventeen 303 = 175 := by rfl
private theorem coverFusion_2 : coverFusion 2 = 2 := by rfl

/--
At the SAME actual involution centralizer and normal covering subgroup, uniform
fixed-table power/fusion laws imply the original three half-order inequalities.
The reference application must identify B,t,T,z and both jointly chosen charts;
the abstract Group/Finite instances alone are not that identification.
-/
theorem original_selected_halfpowers_ne_central
    {B : Type} [Group B] [Finite B]
    (t : B) (ht : orderOf t = 2)
    (T : Subgroup (Subgroup.centralizer ({t} : Set B))) [T.Normal]
    (extensionChart : ConjClasses (Subgroup.centralizer ({t} : Set B)) ≃ Fin 320)
    (coverChart : ConjClasses T ≃ Fin 202)
    (z : Subgroup.center T) (hz : orderOf (z : T) = 2)
    (hzClass : classLabel coverChart (z : T) = 2)
    (hFusion : ∀ y : T,
      classLabel extensionChart (y : Subgroup.centralizer ({t} : Set B)) =
        coverFusion (classLabel coverChart y))
    (hPowerTwo : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 2) = extensionPowerTwo (classLabel extensionChart y))
    (hPowerSeven : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 7) = extensionPowerSeven (classLabel extensionChart y))
    (hPowerSeventeen : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 17) = extensionPowerSeventeen (classLabel extensionChart y))
    (x : Fin 3 → Subgroup.centralizer ({t} : Set B))
    (hClassZero : classLabel extensionChart (x 0) = 175)
    (hClassOne : classLabel extensionChart (x 1) = 291)
    (hClassTwo : classLabel extensionChart (x 2) = 303)
    (hOrderZero : orderOf (x 0) = 2)
    (hOrderOne : orderOf (x 1) = 28)
    (hOrderTwo : orderOf (x 2) = 34) :
    ∀ j : Fin 3, (x j) ^ (orderOf (x j) / 2) ≠
      ((z : T) : Subgroup.centralizer ({t} : Set B)) := by
  have hzExtension :
      classLabel extensionChart ((z : T) : Subgroup.centralizer ({t} : Set B)) = 2 := by
    rw [hFusion (z : T), hzClass, coverFusion_2]
  have hZero : classLabel extensionChart ((x 0) ^ (orderOf (x 0) / 2)) = 175 := by
    rw [hOrderZero]
    change classLabel extensionChart ((x 0) ^ 1) = 175
    simpa only [pow_one] using hClassZero
  have hOne : classLabel extensionChart ((x 1) ^ (orderOf (x 1) / 2)) = 5 := by
    have hTwo := hPowerTwo (x 1)
    rw [hClassOne, powerTwo_291] at hTwo
    have hSeven := hPowerSeven ((x 1) ^ 2)
    rw [hTwo, powerSeven_116] at hSeven
    rw [hOrderOne]
    change classLabel extensionChart ((x 1) ^ 14) = 5
    exact (congrArg (classLabel extensionChart) (pow_mul (x 1) 2 7)).trans hSeven
  have hTwo : classLabel extensionChart ((x 2) ^ (orderOf (x 2) / 2)) = 175 := by
    rw [hOrderTwo]
    change classLabel extensionChart ((x 2) ^ 17) = 175
    rw [hPowerSeventeen (x 2), hClassTwo, powerSeventeen_303]
  have hZeroNe : (x 0) ^ (orderOf (x 0) / 2) ≠
      ((z : T) : Subgroup.centralizer ({t} : Set B)) := by
    intro heq
    have heqLabel : (175 : ℕ) = 2 :=
      hZero.symm.trans ((congrArg (classLabel extensionChart) heq).trans hzExtension)
    exact (by decide : (175 : ℕ) ≠ 2) heqLabel
  have hOneNe : (x 1) ^ (orderOf (x 1) / 2) ≠
      ((z : T) : Subgroup.centralizer ({t} : Set B)) := by
    intro heq
    have heqLabel : (5 : ℕ) = 2 :=
      hOne.symm.trans ((congrArg (classLabel extensionChart) heq).trans hzExtension)
    exact (by decide : (5 : ℕ) ≠ 2) heqLabel
  have hTwoNe : (x 2) ^ (orderOf (x 2) / 2) ≠
      ((z : T) : Subgroup.centralizer ({t} : Set B)) := by
    intro heq
    have heqLabel : (175 : ℕ) = 2 :=
      hTwo.symm.trans ((congrArg (classLabel extensionChart) heq).trans hzExtension)
    exact (by decide : (175 : ℕ) ≠ 2) heqLabel
  exact Fin.cases hZeroNe (Fin.cases hOneNe (Fin.cases hTwoNe (fun i => Fin.elim0 i)))

end Feit.E6TwoOriginalCOMP4HalfPowersR69
