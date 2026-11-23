import Feit.CarterLongestUniquenessR15
import Feit.CarterLiftAveragesR15

/-! The original global longest element reverses every positive root and is
an involution. Its literal representative square lies in the actual torus,
so its original inversion subgroup equals the original U. -/
noncomputable section
namespace Feit.CarterGlobalLongestR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem longest_reverses (a : I) (ha : b.IsPos a) :
    ¬ b.IsPos (C.act C.longest a) := by
  intro hp
  have hn : ¬ b.IsPos (rootAction P C.rootWeyl
      (C.longest * rootReflection P C.rootWeyl a) a) := by
    rw [rootAction_reflection_self]
    exact fun h => ((reflected_self_pos_iff P b _).mp h) hp
  have hh := length_mul_reflection_lt_of_negative P b C.coxeter C.rootWeyl
    C.simple_compat (C.longest * rootReflection P C.rootWeyl a) a ha hn
  rw [mul_assoc, rootReflection_mul_self, mul_one] at hh
  exact (not_lt_of_ge (C.longest_length _)) hh

theorem longest_square : C.longest ^ 2 = 1 := by
  rw [pow_two]
  apply CarterLongestUniquenessR15.eq_one_of_preserves_positive C
  intro a ha
  let beta := C.act C.longest a
  have hn : ¬ b.IsPos beta := longest_reverses C a ha
  have hp := (reflected_self_pos_iff P b beta).mpr hn
  have hnot := longest_reverses C (P.reflectionPerm beta beta) hp
  change ¬ b.IsPos (rootAction P C.rootWeyl C.longest
    (P.reflectionPerm beta beta)) at hnot
  rw [rootAction_reflected_self] at hnot
  have hpos : b.IsPos (rootAction P C.rootWeyl C.longest beta) := by
    by_contra h
    exact hnot ((reflected_self_pos_iff P b _).mpr h)
  simpa only [beta, rootAction, RootCoordinates.act, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_mul, Equiv.Perm.mul_apply] using hpos

theorem inversion_longest_eq_U {p : ℕ} (hBN : SplitBNAxioms C p) :
    C.inversionU C.longest = D.U := by
  have ht : (C.representative C.longest * C.representative C.longest)⁻¹ ∈ D.T := by
    apply D.T.inv_mem
    simpa only [pow_two] using
      CarterRepresentativeDefectR15.power_mem_torus C C.longest 2 (longest_square C)
  have hn := CarterMovingRootGroupsR15.torus_le_normalizer_U C hBN ht
  have he : C.conjugate
      (C.representative C.longest * C.representative C.longest)⁻¹ D.U = D.U :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hn
  change D.U ⊓ C.conjugate
    (C.representative C.longest * C.representative C.longest)⁻¹ D.U = D.U
  rw [he]
  exact le_antisymm inf_le_left (le_inf le_rfl le_rfl)

end Feit.CarterGlobalLongestR15
