import Feit.EmbeddedPairAutomorphismsR3
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Actual ambient lifts make conjugation-times-pair factorizations closed
under products and inverses. Hence checking the literal field/graph/diagonal
generators suffices for their generated subgroup. Both an ambient lift and
the factorization are constructed by subgroup closure, not assumed for every
automorphism. No character or full-automorphism classification is asserted. -/

noncomputable section
namespace Feit.LiftedPairFactorizationR6

variable {G H : Type*} [Group G] [Group H]
  (j : H →* G) (hj : Function.Injective j) (c : G →* MulAut H)
  (hconj : ∀ (g : G) (x : H), j (c g x) = g * j x * g⁻¹)
  (P : Subgroup (MulAut H))

include hj hconj in
/-- A literal commuting square with an actual ambient automorphism gives
covariance of the original conjugation action. -/
theorem covariance (a : MulAut H) (E : MulAut G)
    (hE : ∀ x, E (j x) = j (a x)) (g : G) :
    a * c g = c (E g) * a := by
  ext x
  apply hj
  change j (a (c g x)) = j (c (E g) (a x))
  rw [← hE, hconj, map_mul, map_mul, map_inv, hE, hconj]

/-- The actual lift and actual pair-preserving residual remain witnesses. -/
def HasLiftPairFactor (a : MulAut H) : Prop :=
  ∃ E : MulAut G, (∀ x, E (j x) = j (a x)) ∧
    ∃ (g : G) (b : P), a = c g * b.val

include hj hconj in
theorem factor_mul {a b : MulAut H}
    (ha : HasLiftPairFactor j c P a) (hb : HasLiftPairFactor j c P b) :
    HasLiftPairFactor j c P (a * b) := by
  obtain ⟨E, hE, g, u, hau⟩ := ha
  obtain ⟨F, hF, k, v, hbv⟩ := hb
  refine ⟨E * F, ?_, E k * g, u * v, ?_⟩
  · intro x
    change E (F (j x)) = j (a (b x))
    rw [hF, hE]
  · change a * b = c (E k * g) * (u.val * v.val)
    calc
      a * b = (a * c k) * v.val := by rw [hbv, mul_assoc]
      _ = (c (E k) * a) * v.val := by rw [covariance j hj c hconj a E hE k]
      _ = c (E k * g) * (u.val * v.val) := by rw [hau, map_mul]; simp only [mul_assoc]

include hj hconj in
theorem factor_inv {a : MulAut H} (ha : HasLiftPairFactor j c P a) :
    HasLiftPairFactor j c P a⁻¹ := by
  obtain ⟨E, hE, g, u, hau⟩ := ha
  refine ⟨E.symm, ?_, E.symm g⁻¹, u⁻¹, ?_⟩
  · intro x
    apply E.injective
    rw [E.apply_symm_apply, hE]
    simp
  · change a⁻¹ = c (E.symm g⁻¹) * u.val⁻¹
    have hcov := covariance j hj c hconj a E hE (E.symm g⁻¹)
    rw [E.apply_symm_apply, map_inv c] at hcov
    apply mul_left_cancel (a := a)
    calc
      a * a⁻¹ = 1 := mul_inv_cancel a
      _ = (c g)⁻¹ * a * u.val⁻¹ := by rw [hau]; simp
      _ = a * (c (E.symm g⁻¹) * u.val⁻¹) := by rw [← hcov, mul_assoc]

/-- The constructive property forms a subgroup, using the actual covariance. -/
def factorSubgroup : Subgroup (MulAut H) where
  carrier := HasLiftPairFactor j c P
  one_mem' := by
    refine ⟨1, ?_, 1, 1, ?_⟩
    · intro x; rfl
    · simp
  mul_mem' := factor_mul j hj c hconj P
  inv_mem' := factor_inv j hj c hconj P

include hj hconj in
/-- Exact generator lifts and pair factors suffice for every generated
automorphism; neither its lift nor its residual is supplied as an input. -/
theorem closure_hasLiftPairFactor (T : Set (MulAut H))
    (hT : ∀ a ∈ T, HasLiftPairFactor j c P a)
    (a : MulAut H) (ha : a ∈ Subgroup.closure T) :
    HasLiftPairFactor j c P a :=
  ((Subgroup.closure_le (factorSubgroup j hj c hconj P)).mpr hT) ha

end Feit.LiftedPairFactorizationR6
