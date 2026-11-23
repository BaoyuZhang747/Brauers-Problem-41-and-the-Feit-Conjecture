import Feit.CarterRankOneSignTransferR15
import Feit.RootInversionLengthR15

/-! Actual relative-wall length from the original subsystem longest choices.
Every positive inversion root of the wall lies in its rank-one extension but
outside the Levi span. The derived rank-one sign transfer then controls the
whole product length, without assuming a relative-wall involution or gallery. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRelativeWallLengthR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeWallSignR15 CarterGalleryRootCertificatesR14
open RootCoxeterLengthR14 CarterRankOneSignTransferR15 RootInversionLengthR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem wall_positive_on_subsystem (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support)
    (beta : I) (hbeta : beta ∈ C.rootsIn J) (hpos : b.IsPos beta) :
    b.IsPos (C.act (standardWall C longest J a) beta) := by
  let gamma : I := C.act (longest.value J) beta
  have hgamma : gamma ∈ C.rootsIn J :=
    ((closure_preserves C J hJ _ (longest.in_subgroup J hJ)).1 J
      (fun _ h => h) beta).mpr hbeta
  have hnegative : ¬ b.IsPos gamma := longest.reverses J hJ beta hbeta hpos
  have hnegpos : b.IsPos (P.reflectionPerm gamma gamma) :=
    (reflected_self_pos_iff P b gamma).mpr hnegative
  have hnegmem : P.reflectionPerm gamma gamma ∈ C.rootsIn (insert a J) := by
    change P.root (P.reflectionPerm gamma gamma) ∈ C.rootSpan (insert a J)
    rw [P.root_reflectionPerm, P.reflection_apply_self]
    apply (C.rootSpan (insert a J)).neg_mem
    exact Submodule.span_mono (Set.image_mono
      (show (J : Set I) ⊆ ((insert a J : Finset I) : Set I) from fun i hi =>
        Finset.mem_insert_of_mem hi)) hgamma
  have hn := longest.reverses (insert a J) (Finset.insert_subset ha hJ)
    _ hnegmem hnegpos
  change ¬ b.IsPos (rootAction P C.rootWeyl (longest.value (insert a J))
    (P.reflectionPerm gamma gamma)) at hn
  rw [rootAction_reflected_self] at hn
  have hp : b.IsPos (rootAction P C.rootWeyl (longest.value (insert a J)) gamma) := by
    by_contra h
    exact hn ((reflected_self_pos_iff P b _).mpr h)
  simpa only [gamma, standardWall, rootAction, RootCoordinates.act,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, Equiv.Perm.mul_apply] using hp

theorem wall_inversion_support (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support)
    (beta : I) (hpos : b.IsPos beta)
    (hneg : ¬ b.IsPos (C.act (standardWall C longest J a) beta)) :
    beta ∈ C.rootsIn (insert a J) ∧ beta ∉ C.rootsIn J := by
  have hsmall : longest.value J ∈ Subgroup.closure {v | ∃ i ∈ insert a J,
      v = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)} := by
    apply Subgroup.closure_mono _ (longest.in_subgroup J hJ)
    rintro v ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
  have hwall : standardWall C longest J a ∈ Subgroup.closure {v | ∃ i ∈ insert a J,
      v = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)} :=
    Subgroup.mul_mem _ (longest.in_subgroup (insert a J) (Finset.insert_subset ha hJ)) hsmall
  constructor
  · by_contra hout
    exact hneg (((closure_preserves C (insert a J) (Finset.insert_subset ha hJ)
      _ hwall).2 beta hout).mpr hpos)
  · intro hmem
    exact hneg (wall_positive_on_subsystem C longest J hJ a ha beta hmem hpos)

theorem length_wall_mul_add_of_negative (longest : StandardLongestChoices C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K)
    (a : I) (ha : a ∈ b.support) (haK : a ∉ K)
    (hneg : ¬ b.IsPos (C.act w⁻¹ a)) :
    C.coxeter.length (standardWall C longest K a * w) +
      C.coxeter.length (standardWall C longest K a) = C.coxeter.length w := by
  apply length_mul_add_eq_of_inversions_negative P b C.coxeter C.rootWeyl
    C.simple_compat
  intro beta hp hn
  change ¬ b.IsPos (C.act (standardWall C longest K a) beta) at hn
  change ¬ b.IsPos (C.act w⁻¹ beta)
  obtain ⟨hin, hout⟩ := wall_inversion_support C longest K hK a ha beta hp hn
  exact fun h => hneg ((inverse_transport_sign C J K hJ hK w himage a ha haK
    beta hp hin hout).mp h)

theorem length_wall_mul_of_positive (longest : StandardLongestChoices C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K)
    (a : I) (ha : a ∈ b.support) (haK : a ∉ K)
    (hpos : b.IsPos (C.act w⁻¹ a)) :
    C.coxeter.length (standardWall C longest K a * w) =
      C.coxeter.length (standardWall C longest K a) + C.coxeter.length w := by
  apply length_mul_eq_add_of_inversions_positive P b C.coxeter C.rootWeyl
    C.simple_compat
  intro beta hp hn
  change ¬ b.IsPos (C.act (standardWall C longest K a) beta) at hn
  change b.IsPos (C.act w⁻¹ beta)
  obtain ⟨hin, hout⟩ := wall_inversion_support C longest K hK a ha beta hp hn
  exact (inverse_transport_sign C J K hJ hK w himage a ha haK beta hp hin hout).mpr hpos

end Feit.CarterRelativeWallLengthR15
