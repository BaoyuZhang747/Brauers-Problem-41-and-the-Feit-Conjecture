import Feit.OddDOriginalDiagonalQuotientR57

/-! Attach the literal regular-embedding obstruction to the SAME original G.
The model equivalence and exact Spin/central-torus image identifications are
geometric input data. Onto, kernel, centrality and the order-four target are
derived for one fixed map. No equality of cardinalities is used to choose
an unrelated equivalence, and no original centralizer boundary formula is
silently supplied by the group equivalence. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalDiagonalAmbientR57
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57

variable {H T : Type*} [Group H] [CommGroup T]

/-- The actual torus image is central even though rational quotient points
need not have rational product representatives. -/
theorem torus_image_central (j : Subgroup.center H →* T)
    (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) :
    torusImage j FH FT hf ≤
      Subgroup.center (targetFixed (diagonalKernel j) (FH.prodMap FT) hf) := by
  rintro _ ⟨t,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  obtain ⟨⟨a,b⟩,he⟩ := QuotientGroup.mk'_surjective (diagonalKernel j) g.val
  change g.val * QuotientGroup.mk' (diagonalKernel j) (1,(t : T)) =
    QuotientGroup.mk' (diagonalKernel j) (1,(t : T)) * g.val
  rw [← he, ← map_mul, ← map_mul]
  congr 1
  apply Prod.ext
  · change a * 1 = 1 * a
    simp only [mul_one, one_mul]
  · exact mul_comm b (t : T)

/-- The original ambient boundary, with the exact original N and central
torus subgroups. Every quotient datum here belongs to this single map. -/
theorem original_ambient_data (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (z omega : Subgroup.center H)
    (hz : z ≠ 1) (hzz : z * z = 1) (hw : omega ≠ 1) (hwz : omega ≠ z)
    (hwords : Function.Surjective (centreWord z omega))
    (hHz : FH (z : H) = z) (hHw : FH (omega : H) = omega)
    (hTz : FT (j z) = j z) (hTw : FT (j omega) = j omega)
    (hLangH : ∀ h : H, ∃ a : H, FH a * a⁻¹ = h)
    (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t)
    {G : Type*} [Group G]
    (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT)
      (diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw))
    (N T0 : Subgroup G)
    (hN : N = (spinImage j FH FT
      (diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw)).comap model.toMonoidHom)
    (hT0 : T0 = (torusImage j FH FT
      (diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw)).comap model.toMonoidHom) :
    let hf := diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw
    let q := (boundary j FH FT hf).comp model.toMonoidHom
    Function.Surjective q ∧ q.ker = N ⊔ T0 ∧
      T0 ≤ Subgroup.center G ∧ Nat.card (diagonalKernel j) = 4 := by
  let hf := diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw
  let q := (boundary j FH FT hf).comp model.toMonoidHom
  change Function.Surjective q ∧ q.ker = N ⊔ T0 ∧
    T0 ≤ Subgroup.center G ∧ Nat.card (diagonalKernel j) = 4
  obtain ⟨hq,hker,hcard⟩ := original_diagonal_data j FH FT z omega hz hzz hw hwz
    hwords hHz hHw hTz hTw hLangH hLangT
  refine ⟨hq.comp model.surjective, ?_, ?_, hcard⟩
  · change (boundary j FH FT hf).ker.comap model.toMonoidHom = N ⊔ T0
    rw [hker, ← Subgroup.comap_sup_eq _ _ _ model.surjective, ← hN, ← hT0]
  · intro t ht
    have hm : model t ∈ torusImage j FH FT hf := by
      change t ∈ (torusImage j FH FT hf).comap model.toMonoidHom
      rw [← hT0]
      exact ht
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply model.injective
    simpa only [map_mul] using
      Subgroup.mem_center_iff.mp (torus_image_central j FH FT hf hm) (model g)

end Feit.OddDOriginalDiagonalAmbientR57
