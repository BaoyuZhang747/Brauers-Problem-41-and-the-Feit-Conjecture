import Feit.CarterRankOneSL2PreimageR19
import Feit.CarterBruhatCellCardinalityR19

/-! The opposite original Borels intersect in the original torus. A supplied
root-matching rank-one SL2 map therefore sends its diagonals into that torus:
both root normalizers are derived, rather than assuming torus containment or
normalizer membership of the Weyl matrix. Construction of the matching SL2
map from the original group remains a separate obligation. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRankOneDiagonalTorusR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRankOneRootSubgroupsR19 CarterNegativeLeviR16
open CarterMovingRootGroupsR15 SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem negative_rank_one_iff (i : b.support) (a : I) :
    ¬b.IsPos a ∧ a ∈ C.rootsIn {i.val} ↔ a = P.reflectionPerm i.val i.val := by
  constructor
  · rintro ⟨hn, hm⟩
    rcases (rootsIn_singleton_iff C i.val a).mp hm with he | he
    · subst a
      exact (hn (b.isPos_of_mem_support i.property)).elim
    · exact he
  · rintro rfl
    refine ⟨?_, (rootsIn_singleton_iff C i.val _).mpr (Or.inr rfl)⟩
    intro hp
    exact (CarterGalleryRootCertificatesR14.reflected_self_pos_iff P b i.val).mp hp
      (b.isPos_of_mem_support i.property)

theorem negativeLeviU_singleton (i : b.support) :
    negativeLeviU C {i.val} = C.rootGroup (P.reflectionPerm i.val i.val) := by
  apply le_antisymm
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    rw [(negative_rank_one_iff C i a).mp ha]
  · exact le_iSup_of_le (P.reflectionPerm i.val i.val)
      (le_iSup_of_le ((negative_rank_one_iff C i _).mpr rfl) le_rfl)

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C)

include hBN pin hproduct in
theorem B_inf_oppositeB :
    D.B ⊓ C.conjugate (C.representative C.longest)⁻¹ D.B = D.T := by
  let f : G →* G := (MulAut.conj (C.representative C.longest)⁻¹).toMonoidHom
  have hT : D.T.map f = D.T :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (normalizer_torus (D := D) (D.N.inv_mem (C.lift C.longest).property))
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hx.2
    change f y = x at hyx
    obtain ⟨t, u, htu⟩ := CarterBorelProjectionR15.torus_first_factor C hBN ⟨y, hy⟩
    change y = (t : G) * (u : G) at htu
    have he : x = f (t : G) * f (u : G) := by
      rw [← hyx, htu, map_mul]
    have ht : f (t : G) ∈ D.T := by
      have hm : f (t : G) ∈ D.T.map f := ⟨(t : G), t.property, rfl⟩
      exact (le_of_eq hT) hm
    have hu : f (u : G) ∈ C.negativeU := ⟨u, u.property, rfl⟩
    have huB : f (u : G) ∈ D.B := by
      have hh := D.B.mul_mem (D.B.inv_mem ht.1) hx.1
      simpa only [he, inv_mul_cancel_left] using hh
    have hu1 : f (u : G) = 1 := by
      have hm : f (u : G) ∈ D.B ⊓ C.negativeU := ⟨huB, hu⟩
      rw [CarterBruhatCellCardinalityR19.B_inf_negativeU C hBN hproduct pin] at hm
      exact Subgroup.mem_bot.mp hm
    rw [he, hu1, mul_one]
    exact ht
  · apply le_inf inf_le_left
    change D.T ≤ D.B.map f
    rw [← hT]
    exact Subgroup.map_mono (show D.T ≤ D.B from inf_le_left)

include hBN pin hproduct in
theorem normalizer_negativeU_eq_oppositeB :
    Subgroup.normalizer C.negativeU =
      C.conjugate (C.representative C.longest)⁻¹ D.B := by
  let f : G →* G := (MulAut.conj (C.representative C.longest)⁻¹).toMonoidHom
  change Subgroup.normalizer (D.U.map f) = D.B.map f
  rw [← Subgroup.map_normalizer_eq_of_bijective D.U
    (f := f) (MulAut.conj (C.representative C.longest)⁻¹).bijective,
    CarterUnipotentNormalizerR16.normalizer_U_eq_B C pin hproduct hBN]

variable (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)

include hBN pin hproduct hroot hgeo in
theorem mem_oppositeB_of_mem_levi_normalizes_negative_root (i : b.support) (g : G)
    (hg : g ∈ C.levi {i.val})
    (hn : g ∈ Subgroup.normalizer (C.rootGroup (P.reflectionPerm i.val i.val) : Set G)) :
    g ∈ C.conjugate (C.representative C.longest)⁻¹ D.B := by
  have hJ : ({i.val} : Finset I) ⊆ b.support := by
    intro a ha
    simpa only [Finset.mem_singleton.mp ha] using i.property
  have hs := negative_split C hBN hroot hgeo {i.val} hJ
  have hLR : C.levi {i.val} ≤ Subgroup.normalizer (negativeRadical C {i.val} : Set G) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show negativeRadical C {i.val} ≤ C.levi {i.val} ⊔ negativeRadical C {i.val}
        from le_sup_right)).mp hs.normal)
  have hn' : g ∈ Subgroup.normalizer (negativeLeviU C {i.val} : Set G) := by
    rwa [negativeLeviU_singleton C i]
  have hU : g ∈ Subgroup.normalizer (C.negativeU : Set G) := by
    rw [← negativeLeviU_sup_radical C hBN hproduct hroot {i.val}]
    exact (Subgroup.normalizer_inf_normalizer_le_normalizer_sup
      (negativeLeviU C {i.val}) (negativeRadical C {i.val})) ⟨hn', hLR hg⟩
  rwa [normalizer_negativeU_eq_oppositeB C hBN pin hproduct] at hU

private theorem diagonal_lower_conjugate (t : k) (ht : t ≠ 0) (x : k) :
    diagonal t ht * lower x * (diagonal t ht)⁻¹ = lower (t⁻¹ ^ 2 * x) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, diagonal_inv, diagonal_coe,
    lower_coe, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ht, pow_two, mul_comm, mul_left_comm, mul_assoc]

private theorem diagonal_mem_normalizer_lower_range (t : k) (ht : t ≠ 0) :
    diagonal t ht ∈ Subgroup.normalizer (lowerHom (k := k)).range := by
  have hconj (a : k) (ha : a ≠ 0) (g : Matrix.SpecialLinearGroup (Fin 2) k)
      (hg : g ∈ (lowerHom (k := k)).range) :
      diagonal a ha * g * (diagonal a ha)⁻¹ ∈ (lowerHom (k := k)).range := by
    obtain ⟨x, rfl⟩ := hg
    refine ⟨Multiplicative.ofAdd (a⁻¹ ^ 2 * x.toAdd), ?_⟩
    simpa only [lowerHom_apply, _root_.toAdd_ofAdd] using
      (diagonal_lower_conjugate a ha x.toAdd).symm
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · exact hconj t ht g
  · intro hg
    have hz := hconj t⁻¹ (inv_ne_zero ht) _ hg
    simpa only [← diagonal_inv t ht, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one] using hz

variable (i : b.support) (φ : Matrix.SpecialLinearGroup (Fin 2) k →* G)
  (hupper : (φ.comp upperHom).range = C.rootGroup i.val)
  (hlower : (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val))

include hBN pin hproduct hroot hgeo hupper hlower in
theorem diagonal_image_mem_torus (t : k) (ht : t ≠ 0) :
    φ (diagonal t ht) ∈ D.T := by
  rw [← B_inf_oppositeB C hBN pin hproduct]
  refine ⟨CarterRankOneSL2PreimageR19.diagonal_image_mem_B
    C hBN pin hproduct hgeo i φ hupper hlower t ht, ?_⟩
  apply mem_oppositeB_of_mem_levi_normalizes_negative_root
    C hBN pin hproduct hroot hgeo i
  · exact CarterRankOneSL2PreimageR19.image_mem_levi C i φ hupper hlower _
  · rw [← hlower, MonoidHom.range_comp]
    exact (lowerHom (k := k)).range.le_normalizer_map φ
      ⟨diagonal t ht, diagonal_mem_normalizer_lower_range t ht, rfl⟩

end Feit.CarterRankOneDiagonalTorusR24
