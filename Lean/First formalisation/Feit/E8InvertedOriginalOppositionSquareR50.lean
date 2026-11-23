import Feit.CarterGlobalLongestR15
import Feit.CarterOppositionQuotientR24
import Feit.CarterRepresentativeDefectR15

/-! The canonical opposition representative squares into the SAME original
Levi. The actual ambient longest acts as minus one on roots; this derives
commutation in the original Weyl quotient. Both retained longest-square
results and the retained representative-defect theorem are reused. The lift
section is not assumed multiplicative and no square-membership is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalOppositionSquareR50
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

include hminus in
theorem original_longest_commute (w : D.W) : Commute C.longest w := by
  have hmul (u v : D.W) (a : I) :
      C.act (u*v) a=C.act u (C.act v a) := by
    simp only [RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
  have hsame (a : I) : C.act (C.longest*w) a=C.act (w*C.longest) a := by
    rw [hmul, hmul]
    apply P.root.injective
    calc
      P.root (C.act C.longest (C.act w a)) = -P.root (C.act w a) := hminus _
      _ = -(C.rootWeyl w • P.root a) :=
        congrArg Neg.neg (P.weylGroup_apply_root (C.rootWeyl w) a).symm
      _ = C.rootWeyl w • (-P.root a) := (smul_neg _ _).symm
      _ = C.rootWeyl w • P.root (C.act C.longest a) :=
        congrArg (fun x => C.rootWeyl w • x) (hminus a).symm
      _ = P.root (C.act w (C.act C.longest a)) :=
        P.weylGroup_apply_root (C.rootWeyl w) _
  change C.longest*w=w*C.longest
  apply mul_inv_eq_one.mp
  apply CarterLongestUniquenessR15.eq_one_of_preserves_positive C
  intro a ha
  have he : C.act ((C.longest*w)*(w*C.longest)⁻¹) a=a := by
    rw [hmul, hsame]
    simp [RootCoordinates.act]
  rw [he]
  exact ha

include hminus in
theorem original_opposition_square (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    opposition C longest J ^ 2=1 := by
  rw [opposition, (original_longest_commute C hminus (longest.value J)).mul_pow,
    CarterGlobalLongestR15.longest_square C,
    CarterLongestUniquenessR15.longest_square C longest J hJ, one_mul]

include hminus in
theorem original_lift_square_torus (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    (C.lift (opposition C longest J) : G)^2 ∈ D.T :=
  CarterRepresentativeDefectR15.power_mem_torus C (opposition C longest J) 2
    (original_opposition_square C hminus longest J hJ)

include hminus in
theorem original_lift_square_levi (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    (C.lift (opposition C longest J) : G)^2 ∈ C.levi J :=
  CarterRepresentativeDefectR15.torus_le_levi C J
    (original_lift_square_torus C hminus longest J hJ)

#check original_longest_commute
#check original_opposition_square
#check original_lift_square_torus
#check original_lift_square_levi
end Feit.E8InvertedOriginalOppositionSquareR50
