import Feit.E7OriginalDiagonalSquareGateR55
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! The SAME eta image supplies the principal Tdelta geometry. The original
fixed-point square gate constructs an element outside S; index two gives
the actual factorization, and the image's commutativity forces a proper
intersection with the prescribed noncommuting elements of S. No finite
torus factorization, properness, or complete E7 population is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OriginalDiagonalTorusGeometryR55

variable {D K : Type*} [Group D] [CommGroup K]

theorem original_range_stable (eta : K →* D) (phi : MulAut D) (theta : MulAut K)
    (hcov : ∀ a, phi (eta a) = eta (theta a))
    (u : Subgroup.zpowers phi) (t : D) (ht : t ∈ eta.range) :
    u.val t ∈ eta.range := by
  have hb : Set.BijOn (MulAut.toPerm D phi) (eta.range : Set D) eta.range := by
    refine ⟨?_, phi.injective.injOn, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨theta a, (hcov a).symm⟩
    · rintro _ ⟨a, rfl⟩
      refine ⟨eta (theta.symm a), ⟨theta.symm a, rfl⟩, ?_⟩
      change phi (eta (theta.symm a)) = eta a
      simpa only [MulEquiv.apply_symm_apply] using hcov (theta.symm a)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp u.property
  rw [← hn]
  have hm := (hb.perm_zpow n).mapsTo ht
  rw [← map_zpow] at hm
  change (phi ^ n) t ∈ eta.range at hm
  exact hm

theorem original_supplement (S : Subgroup D) (eta : K →* D)
    (hindex : S.index = 2) (a : K) (ha : eta a ∉ S) :
    ∀ g : D, ∃ s ∈ S, ∃ t ∈ eta.range, s * t = g := by
  intro g
  by_cases hg : g ∈ S
  · exact ⟨g, hg, 1, eta.range.one_mem, mul_one g⟩
  · have hai : (eta a)⁻¹ ∉ S := by simpa only [S.inv_mem_iff] using ha
    have hm : g * (eta a)⁻¹ ∈ S :=
      (Subgroup.mul_mem_iff_of_index_two hindex).mpr
        ⟨fun h => (hg h).elim, fun h => (hai h).elim⟩
    exact ⟨g * (eta a)⁻¹, hm, eta a, ⟨a, rfl⟩, inv_mul_cancel_right g (eta a)⟩

theorem original_proper_intersection (S : Subgroup D) (eta : K →* D)
    (x y : D) (hx : x ∈ S) (hy : y ∈ S) (hxy : x * y ≠ y * x) :
    S ⊓ eta.range < S := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  obtain ⟨a, ha⟩ := (he.ge hx).2
  obtain ⟨b, hb⟩ := (he.ge hy).2
  apply hxy
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b]

open CentralQuotientFixedObstruction

/- The actual fixed-point image and eta are definitionally the same in
the square gate and every returned geometry condition. -/
theorem original_fixed_torus_geometry
    {G L : Type*} [Group G] [CommGroup L]
    (C : Subgroup G) [C.Normal] (F : G →* G)
    (hfix : ∀ c ∈ C, F c = c) (hcentral : C ≤ Subgroup.center G)
    (f : L →* L) (mu : L →* G) (hmu : Function.Injective mu)
    (hF : ∀ c, F (mu c) = mu (f c))
    (eta : sourceFixed f →* targetFixed C F hfix)
    (hproject : ∀ a : sourceFixed f, ∀ c : L, c * c = (a : L) →
      QuotientGroup.mk' C (mu c) = (eta a).val)
    (hroots : ∀ a : sourceFixed f, ∃ c : L, c * c = (a : L))
    (phi : MulAut (targetFixed C F hfix)) (theta : MulAut (sourceFixed f))
    (hcov : ∀ a, phi (eta a) = eta (theta a))
    (hindex : (fixedProjection C F hfix).range.index = 2)
    (a : sourceFixed f) (ha : ¬IsSquare a)
    (x y : targetFixed C F hfix)
    (hx : x ∈ (fixedProjection C F hfix).range)
    (hy : y ∈ (fixedProjection C F hfix).range) (hxy : x * y ≠ y * x) :
    (∀ u : Subgroup.zpowers phi, ∀ t, t ∈ eta.range → u.val t ∈ eta.range) ∧
    (∀ g, ∃ s ∈ (fixedProjection C F hfix).range,
      ∃ t ∈ eta.range, s * t = g) ∧
    (fixedProjection C F hfix).range ⊓ eta.range < (fixedProjection C F hfix).range := by
  have hout : eta a ∉ (fixedProjection C F hfix).range := by
    intro hm
    exact ha ((E7OriginalDiagonalSquareGateR55.original_square_gate
      C F hfix hcentral f mu hmu hF eta hproject hroots a).mp hm)
  exact ⟨original_range_stable eta phi theta hcov,
    original_supplement _ eta hindex a hout,
    original_proper_intersection _ eta x y hx hy hxy⟩

end Feit.E7OriginalDiagonalTorusGeometryR55
