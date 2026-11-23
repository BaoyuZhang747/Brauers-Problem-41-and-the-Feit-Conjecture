import Feit.E7A1D6PrincipalFixedUpperR54
import Feit.CarterTorusPCoreR15
import Feit.CarterRepresentativeDefectR15

/-! One original order-two Levi line for both E7 branches.
The principal torus character is its literal restriction; the nonlinear
twist is its scalar extension. Actual identification with the same dual
involution is the precise torus/Levi duality application, not reconstructed
here. No independent principal order, power law or character is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalSameLineR56
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54 (complexLine)

private theorem subgroup_field_inclusion {M : Type*} [Group M] [Fintype M]
    (phi : MulAut M) (T L : Subgroup M) (h : T ≤ L)
    (hT : T.map phi.toMonoidHom = T) (hL : L.map phi.toMonoidHom = L) :
    ∀ t, Subgroup.inclusion h
      (lowerAction phi T 1 hT (Subgroup.one_mem _) t) =
        lowerAction phi L 1 hL (Subgroup.one_mem _) (Subgroup.inclusion h t) := by
  intro t
  apply Subtype.ext
  rfl

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

/-- The literal inclusion of the original torus in the selected Levi. -/
def torusInclusion (J : Finset I) : C.levi ∅ →* C.levi J :=
  Subgroup.inclusion (by
    rw [CarterTorusPCoreR15.levi_empty C]
    exact CarterRepresentativeDefectR15.torus_le_levi C J)

/-- Restrict the same rational Levi line to the original torus. -/
def principalSource (J : Finset I) (kappaQ : C.levi J →* ℚˣ) :
    C.levi ∅ →* ℚˣ := kappaQ.comp (torusInclusion C J)

/-- The same positive field action commutes with the literal torus inclusion. -/
theorem torusInclusion_field (J : Finset I) :
    ∀ t, torusInclusion C J
      (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) t) =
        lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
          (torusInclusion C J t) := by
  exact subgroup_field_inclusion F.phi (C.levi ∅) (C.levi J)
    (by
      rw [CarterTorusPCoreR15.levi_empty C]
      exact CarterRepresentativeDefectR15.torus_le_levi C J)
    (F.levi_map ∅) (F.levi_map J)

/-- Both branches inherit their exact order and positive-field power laws
from one rational Levi line, with literal scalar-extension compatibility. -/
theorem original_same_line_laws (J : Finset I) (kappaQ : C.levi J →* ℚˣ)
    (hsquare : ∀ z, kappaQ z ^ 2 = 1)
    (hFp : ∀ z, kappaQ (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
      (Subgroup.one_mem _) z) = kappaQ z ^ p) :
    (∀ t, principalSource C J kappaQ t ^ 2 = 1) ∧
    (∀ t, principalSource C J kappaQ
      (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) t) =
        principalSource C J kappaQ t ^ p) ∧
    (∀ z, complexLine kappaQ z ^ 2 = 1) ∧
    (∀ z, complexLine kappaQ
      (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) z) =
        complexLine kappaQ z ^ p) ∧
    complexLine (principalSource C J kappaQ) =
      (complexLine kappaQ).comp (torusInclusion C J) := by
  have hcov := torusInclusion_field C F J
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro t
    exact hsquare (torusInclusion C J t)
  · intro t
    change kappaQ (torusInclusion C J
      (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) t)) =
        kappaQ (torusInclusion C J t) ^ p
    rw [hcov]
    exact hFp _
  · intro z
    change (Units.map (algebraMap ℚ ℂ).toMonoidHom) (kappaQ z) ^ 2 = 1
    rw [← map_pow, hsquare, map_one]
  · intro z
    change (Units.map (algebraMap ℚ ℂ).toMonoidHom)
      (kappaQ (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
        (Subgroup.one_mem _) z)) =
          (Units.map (algebraMap ℚ ℂ).toMonoidHom) (kappaQ z) ^ p
    rw [hFp, map_pow]

end Feit.E7A1D6OriginalSameLineR56
