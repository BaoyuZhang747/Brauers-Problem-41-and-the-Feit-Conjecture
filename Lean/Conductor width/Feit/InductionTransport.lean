import Feit.GaloisInduction

/-!
# Induction under an actual group isomorphism

The finite-sum induction formula is transported by reindexing its summands
and its subgroup denominator. This is used to identify the same induced
character on the original supplement in every intermediate ambient group.
-/

noncomputable section
namespace Feit.InductionTransport

open scoped BigOperators

variable {G K : Type*} [Group G] [Group K]

/-- Restrict a group isomorphism to subgroups with the indicated literal
membership correspondence. -/
def subgroupEquiv (e : G ≃* K) (H : Subgroup G) (L : Subgroup K)
    (h : ∀ x : G, e x ∈ L ↔ x ∈ H) : H ≃* L where
  toFun x := ⟨e x, (h x).mpr x.property⟩
  invFun y := ⟨e.symm y, (h (e.symm y)).mp (by simpa using y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' _ _ := Subtype.ext (e.map_mul _ _)

theorem summand (e : G ≃* K) (H : Subgroup G) (L : Subgroup K)
    (h : ∀ x : G, e x ∈ L ↔ x ∈ H) (ψ : L → ℂ) (g x : G) :
    inductionSummand H (fun t => ψ (subgroupEquiv e H L h t)) g x =
      inductionSummand L ψ (e g) (e x) := by
  classical
  unfold inductionSummand
  have he : (e x)⁻¹ * e g * e x = e (x⁻¹ * g * x) := by simp
  rw [he]
  split_ifs with hg hk hk
  · rfl
  · exact False.elim (hk ((h _).mpr hg))
  · exact False.elim (hg ((h _).mp hk))
  · rfl

/-- Literal induction commutes with group isomorphism transport. -/
theorem induced (e : G ≃* K) [Finite G] [Finite K]
    (H : Subgroup G) (L : Subgroup K)
    (h : ∀ x : G, e x ∈ L ↔ x ∈ H) (ψ : L → ℂ) (g : G) :
    inducedCharacterFunction H (fun t => ψ (subgroupEquiv e H L h t)) g =
      inducedCharacterFunction L ψ (e g) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype K := Fintype.ofFinite K
  unfold inducedCharacterFunction
  have hcard : Nat.card H = Nat.card L := Nat.card_congr (subgroupEquiv e H L h).toEquiv
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ (summand e H L h ψ g)

end Feit.InductionTransport
