import Feit.CarterRepresentativeDefectR15
import Mathlib.RepresentationTheory.Character

/-! A chosen quotient representative need not respect conjugation. Its actual
torus defect acts by inner conjugation on the SAME Levi representation, hence
does not change its character. Normalization memberships remain explicit. -/
noncomputable section
namespace Feit.CarterRepresentativeCharacterR15

section Character
variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  (L : Subgroup G) (rho : Representation K L V)

theorem character_right_factor (n m : G) (t : L) (heq : m = n * (t : G))
    (hn : ∀ l : L, n⁻¹ * (l : G) * n ∈ L)
    (hm : ∀ l : L, m⁻¹ * (l : G) * m ∈ L) (l : L) :
    rho.character ⟨m⁻¹ * (l : G) * m, hm l⟩ =
      rho.character ⟨n⁻¹ * (l : G) * n, hn l⟩ := by
  have harg : (⟨m⁻¹ * (l : G) * m, hm l⟩ : L) =
      t⁻¹ * ⟨n⁻¹ * (l : G) * n, hn l⟩ * (t⁻¹)⁻¹ := by
    apply Subtype.ext
    change m⁻¹ * (l : G) * m =
      (t : G)⁻¹ * (n⁻¹ * (l : G) * n) * ((t : G)⁻¹)⁻¹
    rw [heq]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [harg]
  exact rho.char_conj _ t⁻¹

theorem character_invariant_iff (n m : G) (t : L) (heq : m = n * (t : G))
    (hn : ∀ l : L, n⁻¹ * (l : G) * n ∈ L)
    (hm : ∀ l : L, m⁻¹ * (l : G) * m ∈ L) :
    (∀ l : L, rho.character ⟨m⁻¹ * (l : G) * m, hm l⟩ = rho.character l) ↔
      (∀ l : L, rho.character ⟨n⁻¹ * (l : G) * n, hn l⟩ = rho.character l) := by
  constructor
  · intro h l
    exact (character_right_factor L rho n m t heq hn hm l).symm.trans (h l)
  · intro h l
    exact (character_right_factor L rho n m t heq hn hm l).trans (h l)
end Character

open CarterSplitRootCarrierR14 CarterRepresentativeDefectR15
variable {G I X Y K V : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  [Field K] [AddCommGroup V] [Module K V]

theorem exists_conjugate_torus_factor (w v : D.W) :
    ∃ t : D.T, C.representative w * C.representative v * (C.representative w)⁻¹ =
      C.representative (w * v * w⁻¹) * (t : G) := by
  let a : D.N := C.lift w * C.lift v * (C.lift w)⁻¹
  have hq : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w * v * w⁻¹ := by
    simp only [a, map_mul, map_inv, C.lift_quotient]
  obtain ⟨t, ht⟩ := exists_torus_factor C a (w * v * w⁻¹) hq
  refine ⟨t, ?_⟩
  simpa only [a, RootCoordinates.representative, Subgroup.coe_mul,
    Subgroup.coe_inv] using ht

theorem conjugate_representative_character (J : Finset I)
    (rho : Representation K (C.levi J) V) (w v : D.W)
    (hz : ∀ l : C.levi J,
      (C.representative (w * v * w⁻¹))⁻¹ * (l : G) *
        C.representative (w * v * w⁻¹) ∈ C.levi J)
    (hy : ∀ l : C.levi J,
      (C.representative w * C.representative v * (C.representative w)⁻¹)⁻¹ *
        (l : G) * (C.representative w * C.representative v *
          (C.representative w)⁻¹) ∈ C.levi J) (l : C.levi J) :
    rho.character ⟨(C.representative w * C.representative v *
        (C.representative w)⁻¹)⁻¹ * (l : G) *
          (C.representative w * C.representative v * (C.representative w)⁻¹), hy l⟩ =
      rho.character ⟨(C.representative (w * v * w⁻¹))⁻¹ * (l : G) *
        C.representative (w * v * w⁻¹), hz l⟩ := by
  obtain ⟨t, ht⟩ := exists_conjugate_torus_factor C w v
  exact character_right_factor (C.levi J) rho (C.representative (w * v * w⁻¹))
    (C.representative w * C.representative v * (C.representative w)⁻¹)
    (Subgroup.inclusion (torus_le_levi C J) t) ht hz hy l

end Feit.CarterRepresentativeCharacterR15
