import Feit.CarterLeviSylowR16
import Feit.CarterStandardLongestConstructionR15
import Feit.NormalPCoreNormalizerR6

/-! The characteristic local p-core is killed by an actual subsystem-longest
normalizer. No representative membership in the Levi or local BN-pair is assumed. -/
noncomputable section
namespace Feit.CarterLeviPCoreR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterMovingRootGroupsR15 CarterRelativeWallSignR15
open NormalPCoreR6

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C)

include hproduct in
theorem inversion_longest_eq_positive (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    C.inversionU (longest.value J) = positiveLeviU C J := by
  rw [CarterInversionGeneratedR15.inversion_eq_generated C hproduct]
  unfold positiveLeviU
  congr 1
  ext a
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp, ?_⟩
    by_contra ha
    exact hn (((closure_preserves C J hJ _ (longest.in_subgroup J hJ)).2 a ha).mpr hp)
  · rintro ⟨hp, ha⟩
    exact ⟨hp, longest.reverses J hJ a ha hp⟩

include hBN hroot in
theorem longest_normalizes_levi (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    C.representative (longest.value J) ∈ Subgroup.normalizer (C.levi J : Set G) := by
  let w := longest.value J
  have hs (a : I) : C.act w a ∈ C.rootsIn J ↔ a ∈ C.rootsIn J :=
    (closure_preserves C J hJ w (longest.in_subgroup J hJ)).1 J (fun _ h => h) a
  have hset : C.act w '' C.rootsIn J = C.rootsIn J := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hs z).mpr hz
    · intro ha
      refine ⟨(C.act w).symm a, ?_, (C.act w).apply_symm_apply a⟩
      apply (hs _).mp
      simpa only [Equiv.apply_symm_apply] using ha
  have hT : D.T.map (MulAut.conj (C.representative w)).toMonoidHom = D.T :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (normalizer_torus (D := D) (C.lift w).property)
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change (D.T ⊔ C.generatedRoots (C.rootsIn J)).map
    (MulAut.conj (C.representative w)).toMonoidHom = _
  rw [Subgroup.map_sup, hT]
  change D.T ⊔ C.conjugate (C.representative w) (C.generatedRoots (C.rootsIn J)) =
    D.T ⊔ C.generatedRoots (C.rootsIn J)
  rw [generatedRoots_conjugate C hBN hroot, hset]

include hproduct in
theorem longest_positive_le_negative (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    C.conjugate (C.representative (longest.value J)) (positiveLeviU C J) ≤
      C.negativeU := by
  let n := C.representative (longest.value J)
  have hv : positiveLeviU C J ≤ C.conjugate n⁻¹ C.negativeU := by
    rw [← inversion_longest_eq_positive C hproduct longest J hJ]
    change D.U ⊓ C.conjugate (C.representative C.longest * n)⁻¹ D.U ≤ _
    rw [mul_inv_rev, conjugate_mul]
    exact inf_le_right
  calc
    C.conjugate n (positiveLeviU C J) ≤
        C.conjugate n (C.conjugate n⁻¹ C.negativeU) := Subgroup.map_mono hv
    _ = C.negativeU := by
      rw [← conjugate_mul, mul_inv_cancel]
      apply le_antisymm
      · rintro x ⟨y, hy, hxy⟩
        have he : y = x := by
          change 1 * y * (1 : G)⁻¹ = x at hxy
          simpa only [one_mul, inv_one, mul_one] using hxy
        exact he ▸ hy
      · intro x hx
        refine ⟨x, hx, ?_⟩
        change 1 * x * (1 : G)⁻¹ = x
        simp only [one_mul, inv_one, mul_one]

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : StandardLeviSplits C)

include hBN hproduct hroot pin hgeo in
theorem levi_pCore_eq_bot (J : Finset I) (hJ : J ⊆ b.support) :
    pCore p (C.levi J) = ⊥ := by
  let longest := CarterStandardLongestConstructionR15.choices C
  let n := C.representative (longest.value J)
  let Q : Subgroup G := (pCore p (C.levi J)).map (C.levi J).subtype
  have hlocal := CarterLeviSylowR16.normal_p_subgroup_le_positive
    C pin hproduct hBN hgeo J hJ (pCore p (C.levi J))
    (pCore_normal p (C.levi J)) (pCore_isPGroup p (C.levi J))
  have hQV : Q ≤ positiveLeviU C J := by
    rintro x ⟨y, hy, rfl⟩
    exact hlocal hy
  have hn : n ∈ Subgroup.normalizer (C.levi J : Set G) :=
    longest_normalizes_levi C hBN hroot longest J hJ
  have hQn : n ∈ Subgroup.normalizer (Q : Set G) :=
    NormalPCoreNormalizerR6.normalizer_le_pCoreNormalizer p (C.levi J) hn
  have he : C.conjugate n Q = Q := Subgroup.mem_normalizer_iff_map_conj_eq.mp hQn
  have hQneg : Q ≤ C.negativeU := by
    rw [← he]
    exact (Subgroup.map_mono hQV).trans
      (longest_positive_le_negative C hproduct longest J hJ)
  have hQU : Q ≤ D.U := hQV.trans (by
    rw [← positiveLeviU_sup_radical C hBN hproduct J]
    exact le_sup_left)
  have hQbot : Q = ⊥ := by
    apply le_bot_iff.mp
    rw [← CarterUnipotentNormalizerR16.U_inf_negativeU C pin hproduct]
    exact le_inf hQU hQneg
  exact ((pCore p (C.levi J)).map_eq_bot_iff_of_injective Subtype.val_injective).mp hQbot

include hBN hproduct hroot pin hgeo in
theorem normal_p_subgroup_eq_bot (J : Finset I) (hJ : J ⊆ b.support)
    (H : Subgroup (C.levi J)) (hH : H.Normal) (hpH : IsPGroup p H) : H = ⊥ := by
  letI : H.Normal := hH
  have h := normal_pSubgroup_le_pCore p H hpH
  rw [levi_pCore_eq_bot C hBN hproduct hroot pin hgeo J hJ] at h
  exact le_bot_iff.mp h

end Feit.CarterLeviPCoreR16
