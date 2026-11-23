import Feit.E7OrderThreeOriginalSeriesR43

/-! Original A5A2 order-three/order-six separation, `e7_order_three.tex`
lines137-147. The rational-series partition and central-twist rule are the
precise GM inputs. Order six and nonconjugacy are deduced from the actual
central involution and order-three parameter, so disjointness is no longer
an independent original premise in the all33 restriction/inflation result. -/

noncomputable section
namespace Feit.E7OrderThreeTwistedSeriesR43
open PartitionJordanStringsR3

variable {G D N : Type} [Group G] [Group D] [Group N] [Finite D] [Finite N]

theorem not_isConj (s z : G) (hs : orderOf s = 3) (hz : orderOf z = 2)
    (hcentral : z ∈ Subgroup.center G) : ¬ IsConj s (z * s) := by
  have hc : Commute z s := (Subgroup.mem_center_iff.mp hcentral s).symm
  have hzs : orderOf (z * s) = 6 := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz, hs]; decide), hz, hs]
  intro h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have he : orderOf (z * s) = orderOf s := by
    rw [← hg]
    exact (MulAut.conj g).orderOf_eq s
  rw [hzs, hs] at he
  contradiction

theorem original_all33 (s z : G) (hs : orderOf s = 3) (hz : orderOf z = 2)
    (hcentral : z ∈ Subgroup.center G) (series : G → Set (Irr D))
    (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (series t) (series u))
    (S : Subgroup D) [S.Normal] (epsilon : D ⧸ S →* ℂˣ)
    (hindex : Nat.card (D ⧸ S) = 2) (hne : epsilon ≠ 1)
    (htwist : ∀ chi ∈ series s,
      chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ series (z * s))
    (pi : N →* S) (hpi : Function.Surjective pi) (Z : Subgroup N) (hker : pi.ker = Z)
    (EN : Set (Irr N))
    (labelsD : (PartitionOf 6 × PartitionOf 3) ≃ series s)
    (labelsN : (PartitionOf 6 × PartitionOf 3) ≃ EN)
    (hSFTV : ∀ chi ∈ series s, ∀ theta : Irr N,
      Irr.LiesAbove (S.subtype.comp pi) theta chi → theta ∈ EN) :
    Nat.card EN = 33 ∧
      ∃ lift : series s ≃ EN,
        (∀ chi : series s, ∃ rho : OrdinaryIrreducibleCharacter S,
          rho.character = (chi.val : D → ℂ) ∘ S.subtype ∧
          (lift chi).val = Irr.ofOrdinary (rho.pullback pi hpi)) ∧
        ∀ theta : EN, ∀ x : N, x ∈ Z → theta.val x = theta.val 1 :=
  E7OrderThreeOriginalSeriesR43.original_all33 S (series s) (series (z * s))
    epsilon hindex hne (hpartition s (z * s) (not_isConj s z hs hz hcentral)) htwist
    pi hpi Z hker EN labelsD labelsN hSFTV

end Feit.E7OrderThreeTwistedSeriesR43
