import Feit.CarterOriginalBaseFactProposalsR14
import Feit.LinearCharacters

/-! For the SAME principal torus line, actual wall-pair stability and
order five force triviality on the rank-one root-generated intersection
once that SAME wall is shown to invert the intersection. The finite
intersection inversion is an explicit geometric obligation; neither the
rational root pairing nor additive field pinning is claimed to prove it. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalTorusKernelR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (a : I)
  (lam : C.levi ∅ →* ℂˣ)

theorem kernel_of_order_five
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (standardWall C longest ∅ a))
    (horder : orderOf lam = 5)
    (hinv : ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) →
      (C.representative (standardWall C longest ∅ a))⁻¹ * (t : G) *
        C.representative (standardWall C longest ∅ a) = (t : G)⁻¹) :
    ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1 := by
  obtain ⟨_, hmem, hchar⟩ := hpair
  intro t ht
  have he : (⟨(C.representative (standardWall C longest ∅ a))⁻¹ * (t : G) *
      C.representative (standardWall C longest ∅ a), hmem t⟩ : C.levi ∅) = t⁻¹ :=
    Subtype.ext (hinv t ht)
  have hc := hchar t
  change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character _ =
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character t at hc
  have hu : lam ⟨(C.representative (standardWall C longest ∅ a))⁻¹ * (t : G) *
      C.representative (standardWall C longest ∅ a), hmem t⟩ = lam t := by
    apply Units.ext
    simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using hc
  rw [he, map_inv] at hu
  have hsq : lam t * lam t = 1 := by
    calc
      lam t * lam t = (lam t)⁻¹ * lam t :=
        congrArg (fun z : ℂˣ => z * lam t) hu.symm
      _ = 1 := inv_mul_cancel _
  have hp : lam ^ 5 = 1 := by
    simpa only [horder] using pow_orderOf_eq_one lam
  have ht5 : lam t ^ 5 = 1 := by
    simpa using DFunLike.congr_fun hp t
  have hr : lam t ^ 5 = lam t := by
    calc
      lam t ^ 5 = ((lam t * lam t) * (lam t * lam t)) * lam t := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = lam t := by simp only [hsq, one_mul]
  exact hr.symm.trans ht5

end Feit.CarterPrincipalTorusKernelR19
