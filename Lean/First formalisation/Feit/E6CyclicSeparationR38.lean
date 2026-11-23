import Feit.E6CyclicSubgroupR38

/-! The original E6 central quotient on the SAME cyclic subgroup.
The hypotheses below are point-group consequences of the selected Levi/torus
geometry. In particular they do not assert injectivity on A or separation of L.
No coprimality assumption on the order of A is used. -/

noncomputable section
namespace Feit.E6CyclicSeparationR38

variable {G Q : Type*} [Group G] [Group Q]

private theorem eq_one_of_two_three (x : Q) (n m : ℕ)
    (h2 : x ^ (2 ^ n) = 1) (h3 : x ^ (3 ^ m) = 1) : x = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes
    (((by decide : Nat.Coprime 2 3).pow_left n).pow_right m)
    (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)

/-- The central cube kernel misses the actual 2-primary carrier intersection. -/
theorem original_injective (pi : G →* Q) (B T : Subgroup G)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1) :
    Function.Injective (pi.comp B.subtype) := by
  apply (injective_iff_map_eq_one (pi.comp B.subtype)).mpr
  intro x hx
  change pi (x : G) = 1 at hx
  obtain ⟨n, hn⟩ := hinter x x.property (hker x hx)
  apply Subtype.ext
  exact eq_one_of_two_three (x : G) n 1 hn (by simpa using hcube x hx)

/-- Image intersection is tested in the original torus, then against Delta. -/
theorem image_disjoint (pi : G →* Q) (B T : Subgroup G) (Delta : Subgroup Q)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hDelta : Delta ≤ T.map pi)
    (hthree : ∀ d, d ∈ Delta → ∃ m : ℕ, d ^ (3 ^ m) = 1) :
    Disjoint (B.map pi) Delta := by
  apply Subgroup.disjoint_def.mpr
  intro d hd hdD
  obtain ⟨x, hxB, rfl⟩ := hd
  obtain ⟨t, ht, hpt⟩ := hDelta hdD
  have hxt : pi (x * t⁻¹) = 1 := by
    rw [map_mul, map_inv, hpt, mul_inv_cancel]
  have hxT : x ∈ T := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      T.mul_mem (hker (x * t⁻¹) hxt) ht
  obtain ⟨n, hn⟩ := hinter x hxB hxT
  obtain ⟨m, hm⟩ := hthree (pi x) hdD
  apply eq_one_of_two_three (pi x) n m _ hm
  rw [← map_pow, hn, map_one]

/-- Literal original quotient after conjugation by the supplied Lang witness. -/
def conjugatedMap (pi : G →* Q) (A : Subgroup G) (b : G) : A →* Q :=
  pi.comp ((MulAut.conj b).toMonoidHom.comp A.subtype)

private theorem conjugated_injective (pi : G →* Q) (A B : Subgroup G)
    (hAB : A ≤ B) (b : G) (hb : b ∈ B)
    (hinj : Function.Injective (pi.comp B.subtype)) :
    Function.Injective (conjugatedMap pi A b) := by
  intro x y hxy
  have hx : b * (x : G) * b⁻¹ ∈ B :=
    B.mul_mem (B.mul_mem hb (hAB x.property)) (B.inv_mem hb)
  have hy : b * (y : G) * b⁻¹ ∈ B :=
    B.mul_mem (B.mul_mem hb (hAB y.property)) (B.inv_mem hb)
  have hsub : (⟨b * (x : G) * b⁻¹, hx⟩ : B) = ⟨b * (y : G) * b⁻¹, hy⟩ :=
    hinj hxy
  have hval := congrArg Subtype.val hsub
  apply Subtype.ext
  exact (MulAut.conj b).injective hval

/-- The same A maps isomorphically onto the literal L, disjoint from Delta. -/
theorem original_transport (pi : G →* Q) (A B T : Subgroup G)
    (Delta : Subgroup Q) (hAB : A ≤ B) (b : G) (hb : b ∈ B)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hDelta : Delta ≤ T.map pi)
    (hthree : ∀ d, d ∈ Delta → ∃ m : ℕ, d ^ (3 ^ m) = 1) :
    ∃ e : A ≃* (conjugatedMap pi A b).range,
      (∀ a : A, (e a : Q) = pi (b * (a : G) * b⁻¹)) ∧
      Disjoint (conjugatedMap pi A b).range Delta := by
  have hinj := conjugated_injective pi A B hAB b hb
    (original_injective pi B T hker hcube hinter)
  refine ⟨MonoidHom.ofInjective hinj, ?_, ?_⟩
  · intro a
    rfl
  · apply Subgroup.disjoint_def.mpr
    intro d hd hdD
    obtain ⟨a, rfl⟩ := hd
    apply Subgroup.disjoint_def.mp (image_disjoint pi B T Delta hker hinter hDelta hthree)
      (x := conjugatedMap pi A b a) _ hdD
    exact ⟨b * (a : G) * b⁻¹,
      B.mul_mem (B.mul_mem hb (hAB a.property)) (B.inv_mem hb), rfl⟩

end Feit.E6CyclicSeparationR38
