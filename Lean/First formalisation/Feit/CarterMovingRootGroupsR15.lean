import Feit.CarterOriginalBaseFactProposalsR14
import Feit.CarterRepresentativeDefectR15
import Feit.CarterMovingRootSpanR14

/-! Weyl conjugation of the original root subgroups and generated Levis.
The original root-transporter correspondence remains an explicit old-fact
parameter. Torus normalization and the defect of the actual section are
derived; no multiplicative section or moving Gamma law is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovingRootGroupsR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem normalizer_torus : D.N ≤ Subgroup.normalizer D.T := by
  change D.N ≤ Subgroup.normalizer (D.B ⊓ D.N : Subgroup G)
  exact Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mp D.torusNormal

theorem conjugate_mul (g h : G) (H : Subgroup G) :
    C.conjugate (g * h) H = C.conjugate g (C.conjugate h H) := by
  unfold RootCoordinates.conjugate
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem torus_le_normalizer_conjugate (H : Subgroup G)
    (hH : D.T ≤ Subgroup.normalizer H) (n : G) (hn : n ∈ D.N) :
    D.T ≤ Subgroup.normalizer (C.conjugate n H) := by
  intro t ht
  apply H.le_normalizer_map (MulAut.conj n).toMonoidHom
  refine ⟨n⁻¹ * t * n, hH ?_, ?_⟩
  · exact (Subgroup.mem_normalizer_iff''.mp (normalizer_torus (D := D) hn) t).mp ht
  · simp [MulAut.conj_apply, mul_assoc]

variable {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem torus_le_normalizer_U : D.T ≤ Subgroup.normalizer D.U :=
  inf_le_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hBN.U_le_B).mp
    hBN.U_normal)

include hBN in
theorem torus_le_normalizer_simple (i : b.support) :
    D.T ≤ Subgroup.normalizer (C.simpleRootGroup i) := by
  have hU := torus_le_normalizer_U C hBN
  have hneg : D.T ≤ Subgroup.normalizer C.negativeU :=
    torus_le_normalizer_conjugate C D.U hU (C.representative C.longest)⁻¹
      (D.N.inv_mem (C.lift C.longest).property)
  have hi : D.T ≤ Subgroup.normalizer
      (C.rightConjugate C.negativeU (C.representative (C.coxeter.simple i))) :=
    torus_le_normalizer_conjugate C C.negativeU hneg
      (C.representative (C.coxeter.simple i))⁻¹
      (D.N.inv_mem (C.lift (C.coxeter.simple i)).property)
  exact (le_inf hU hi).trans Subgroup.inf_normalizer_le_normalizer_inf

include hBN in
theorem torus_conjugate_simple (t : D.T) (i : b.support) :
    C.conjugate (t : G) (C.simpleRootGroup i) = C.simpleRootGroup i :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (torus_le_normalizer_simple C hBN i t.property)

variable (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem rootGroup_conjugate (w : D.W) (a : I) :
    C.conjugate (C.representative w) (C.rootGroup a) = C.rootGroup (C.act w a) := by
  obtain ⟨t, ht⟩ := CarterRepresentativeDefectR15.exists_torus_factor C
    (C.lift w * C.lift (C.rootTransporter a).1) (w * (C.rootTransporter a).1)
    (by rw [map_mul, C.lift_quotient, C.lift_quotient])
  change C.representative w * C.representative (C.rootTransporter a).1 =
    C.representative (w * (C.rootTransporter a).1) * (t : G) at ht
  have hact : C.act (w * (C.rootTransporter a).1) (C.rootTransporter a).2 =
      C.act w a := by
    have hm : C.act (w * (C.rootTransporter a).1) (C.rootTransporter a).2 =
        C.act w (C.act (C.rootTransporter a).1 (C.rootTransporter a).2) := by
      simp [RootCoordinates.act]
    have hs : C.act (C.rootTransporter a).1 (C.rootTransporter a).2 = a :=
      C.rootTransporter_spec a
    rw [hm, hs]
  change C.conjugate (C.representative w)
    (C.conjugate (C.representative (C.rootTransporter a).1)
      (C.simpleRootGroup (C.rootTransporter a).2)) = _
  rw [← conjugate_mul, ht, conjugate_mul, torus_conjugate_simple C hBN]
  rw [← hroot, hact]

include hBN hroot in
theorem generatedRoots_conjugate (w : D.W) (A : Set I) :
    C.conjugate (C.representative w) (C.generatedRoots A) =
      C.generatedRoots (C.act w '' A) := by
  change (⨆ a ∈ A, C.rootGroup a).map (MulAut.conj (C.representative w)).toMonoidHom = _
  simp only [Subgroup.map_iSup]
  change (⨆ a ∈ A, C.conjugate (C.representative w) (C.rootGroup a)) = _
  simp only [rootGroup_conjugate C hBN hroot]
  change (⨆ a ∈ A, C.rootGroup (C.act w a)) = ⨆ z ∈ C.act w '' A, C.rootGroup z
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun ha => ?_
    exact le_iSup_of_le (C.act w a) (le_iSup_of_le ⟨a, ha, rfl⟩ le_rfl)
  · refine iSup_le fun z => iSup_le fun hz => ?_
    obtain ⟨a, ha, rfl⟩ := hz
    exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)

theorem rootsIn_image (w : D.W) (J : Finset I) :
    C.act w '' C.rootsIn J = C.rootsIn (C.imageSimple w J) := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (CarterMovingRootSpanR14.rootsIn_act_iff C J w z).mpr hz
  · intro ha
    refine ⟨(C.act w).symm a, ?_, (C.act w).apply_symm_apply a⟩
    apply (CarterMovingRootSpanR14.rootsIn_act_iff C J w _).mp
    simpa only [Equiv.apply_symm_apply] using ha

include hBN hroot in
theorem levi_conjugate (w : D.W) (J : Finset I) :
    C.conjugate (C.representative w) (C.levi J) = C.levi (C.imageSimple w J) := by
  have hT : D.T.map (MulAut.conj (C.representative w)).toMonoidHom = D.T :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (normalizer_torus (D := D) (C.lift w).property)
  change (D.T ⊔ C.generatedRoots (C.rootsIn J)).map
    (MulAut.conj (C.representative w)).toMonoidHom = _
  rw [Subgroup.map_sup, hT]
  change D.T ⊔ C.conjugate (C.representative w) (C.generatedRoots (C.rootsIn J)) = _
  rw [generatedRoots_conjugate C hBN hroot, rootsIn_image]
  rfl

end Feit.CarterMovingRootGroupsR15
