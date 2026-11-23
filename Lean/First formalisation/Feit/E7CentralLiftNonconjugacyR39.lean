import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Conj

/-! The original central-isogeny lift argument. Algebraic surjectivity of the
centralizer map is a separate structural input, specialized to the SAME pi.
No rational-point surjectivity or Lang classification is asserted here. -/

namespace Feit.E7CentralLiftNonconjugacyR39

/-- Two different lifts differing by a central kernel element are not conjugate
when the SAME centralizer map is surjective on geometric points. -/
theorem not_isConj_of_centralizer_lifts {G H : Type*} [Group G] [Group H]
    (pi : G →* H) (s z : G)
    (hker : ∀ x, pi x = 1 → x ∈ Subgroup.center G)
    (hlift : ∀ y, Commute y (pi s) → ∃ m, Commute m s ∧ pi m = y)
    (hz : pi z = 1) (hne : z ≠ 1) : ¬ IsConj s (z * s) := by
  rintro h
  obtain ⟨n, hn⟩ := isConj_iff.mp h
  have hp : pi n * pi s * (pi n)⁻¹ = pi s := by
    simpa only [map_mul, map_inv, hz, one_mul] using congrArg pi hn
  have hc : Commute (pi n) (pi s) := mul_inv_eq_iff_eq_mul.mp hp
  obtain ⟨m, hm, hmp⟩ := hlift (pi n) hc
  have hk : pi (m⁻¹ * n) = 1 := by
    rw [map_mul, map_inv, hmp, inv_mul_cancel]
  have hkcomm : Commute (m⁻¹ * n) s :=
    (Subgroup.mem_center_iff.mp (hker _ hk) s).symm
  have hncomm : Commute n s := by
    simpa only [mul_inv_cancel_left] using hm.mul_left hkcomm
  have he : z * s = s := hn.symm.trans hncomm.mul_inv_cancel
  apply hne
  exact mul_right_cancel (he.trans (one_mul s).symm)

end Feit.E7CentralLiftNonconjugacyR39
