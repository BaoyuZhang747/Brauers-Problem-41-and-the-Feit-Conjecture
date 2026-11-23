import Feit.ActualBrauerProjectionR2
import Feit.ModularBlockGroupCoordinatesR2

/-! Coordinate invariance of the literal centralizer projection and its maximal
nonzero p-subgroup predicate. All maps are genuine group-algebra basis maps;
no block-theoretic or published input is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.ActualBrauerProjectionR2
open ModularBlocks

universe u
variable {K G H : Type u} [Field K] [Group G] [Group H]

theorem mem_centralizer_map_iff (e : G ≃* H) (D : Subgroup G) (g : G) :
    e g ∈ Subgroup.centralizer (D.map e.toMonoidHom : Set H) ↔
      g ∈ Subgroup.centralizer (D : Set G) := by
  constructor
  · intro h d hd
    apply e.injective
    simpa only [map_mul] using h (e d) ⟨d, hd, rfl⟩
  · intro h y hy
    obtain ⟨d, hd, rfl⟩ := hy
    change e d * e g = e g * e d
    simpa only [map_mul] using congrArg e (h d hd)

theorem projection_groupEquiv_ne_zero_iff (e : G ≃* H) (D : Subgroup G)
    (x : MonoidAlgebra K G) :
    projection (D.map e.toMonoidHom) (MonoidAlgebra.mapDomainRingEquiv K e x) ≠ 0 ↔
      projection D x ≠ 0 := by
  rw [projection_ne_zero_iff, projection_ne_zero_iff]
  constructor
  · rintro ⟨y, hy, hn⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · apply (mem_centralizer_map_iff e D (e.symm y)).mp
      simpa only [e.apply_symm_apply] using hy
    · rw [MonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply] at hn
      exact hn
  · rintro ⟨g, hg, hn⟩
    refine ⟨e g, (mem_centralizer_map_iff e D g).mpr hg, ?_⟩
    rw [MonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
    change x.coeff (e.symm (e g)) ≠ 0
    simpa only [e.symm_apply_apply] using hn

theorem map_groupEquiv_symm (e : G ≃* H) (D : Subgroup G) :
    (D.map e.toMonoidHom).map e.symm.toMonoidHom = D := by
  ext g
  simp only [Subgroup.mem_map_equiv, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]

theorem isDefectGroup_groupEquiv {p : ℕ} [Fact p.Prime] [CharP K p]
    (e : G ≃* H) (b : Block K G) (D : Subgroup G)
    (hD : IsDefectGroupByProjection p b D) :
    IsDefectGroupByProjection p (blockGroupEquiv e b) (D.map e.toMonoidHom) := by
  refine ⟨hD.1.of_equiv (e.subgroupMap D),
    (projection_groupEquiv_ne_zero_iff e D b.val).mpr hD.2.1, ?_⟩
  intro Q hDQ hQ hn
  have hle : D ≤ Q.map e.symm.toMonoidHom := by
    intro d hd
    exact ⟨e d, hDQ ⟨d, hd, rfl⟩, e.symm_apply_apply d⟩
  have hn' : projection (Q.map e.symm.toMonoidHom) b.val ≠ 0 := by
    apply (projection_groupEquiv_ne_zero_iff e (Q.map e.symm.toMonoidHom) b.val).mp
    have hm : (Q.map e.symm.toMonoidHom).map e.toMonoidHom = Q := by
      ext q
      simp only [Subgroup.mem_map_equiv, MulEquiv.symm_symm, MulEquiv.apply_symm_apply]
    rw [hm]
    exact hn
  have hmax := hD.2.2 _ hle (hQ.of_equiv (e.symm.subgroupMap Q)) hn'
  intro q hq
  refine ⟨e.symm q, hmax ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩

theorem isDefectGroup_groupEquiv_iff {p : ℕ} [Fact p.Prime] [CharP K p]
    (e : G ≃* H) (b : Block K G) (D : Subgroup G) :
    IsDefectGroupByProjection p (blockGroupEquiv e b) (D.map e.toMonoidHom) ↔
      IsDefectGroupByProjection p b D := by
  refine ⟨fun h => ?_, isDefectGroup_groupEquiv e b D⟩
  have h' := isDefectGroup_groupEquiv e.symm (blockGroupEquiv e b)
    (D.map e.toMonoidHom) h
  rw [map_groupEquiv_symm] at h'
  change IsDefectGroupByProjection p ((blockGroupEquiv e).symm (blockGroupEquiv e b)) D at h'
  simpa only [Equiv.symm_apply_apply] using h'

theorem center_map_groupEquiv (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    change g ∈ Subgroup.center G at hg
    change e g ∈ Subgroup.center H
    rw [Subgroup.mem_center_iff] at hg ⊢
    intro k
    simpa only [map_mul, e.apply_symm_apply] using congrArg e (hg (e.symm k))
  · intro hh
    refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
    change e.symm h ∈ Subgroup.center G
    rw [Subgroup.mem_center_iff] at hh ⊢
    intro g
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using hh (e g)

theorem isDefectGroup_center_groupEquiv_iff {p : ℕ} [Fact p.Prime] [CharP K p]
    (e : G ≃* H) (b : Block K G) :
    IsDefectGroupByProjection p (blockGroupEquiv e b) (Subgroup.center H) ↔
      IsDefectGroupByProjection p b (Subgroup.center G) := by
  simpa only [center_map_groupEquiv] using
    isDefectGroup_groupEquiv_iff e b (Subgroup.center G)

end Feit.ActualBrauerProjectionR2
