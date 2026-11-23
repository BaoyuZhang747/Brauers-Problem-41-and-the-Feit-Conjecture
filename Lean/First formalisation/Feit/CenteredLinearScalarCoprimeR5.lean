import Feit.CenteredLinearScalarElementR5
import Feit.WeightedUnipotentPGroupR2

/-!
The one-string scalar has the original field-unit order, provided that
string is nonempty.  Its order is prime to the characteristic, while the
literal U2 image has prime-power order.  Thus the coprimality premise of
the selected-constituent projector is proved from the actual finite field.
The determinant condition is the only scalar-specific hypothesis.
-/

noncomputable section
open scoped Classical

namespace Feit.CenteredLinearScalarCoprimeR5
open CenteredJordanSumR2 CenteredLinearScalarElementR5
open CenteredLinearEmbeddedPairR3 EmbeddedHeisenbergInductionR3

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

theorem scalarHom_injective (hs₀ : 0 < lengths s₀) :
    Function.Injective (scalarHom K lengths s₀) := by
  intro x y he
  apply Units.ext
  have h := congrArg (fun g : (Matrix (Index lengths) (Index lengths) K)ˣ =>
    g.val ⟨s₀, ⟨0, hs₀⟩⟩ ⟨s₀, ⟨0, hs₀⟩⟩) he
  simpa using h

theorem special_order (hs₀ : 0 < lengths s₀) (x : Kˣ) (hx : x ^ lengths s₀ = 1) :
    orderOf (special K lengths s₀ x hx) = orderOf x := by
  rw [← orderOf_injective Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective, toGL_special]
  exact orderOf_injective (scalarHom K lengths s₀) (scalarHom_injective K lengths s₀ hs₀) x

variable [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

omit [Fintype S] [DecidableEq S] in
/-- The finite field actually supplies the manuscript scalar of order
gcd(k,q-1).  This is an existence theorem, not an extra source datum. -/
theorem exists_source_unit : ∃ x : Kˣ,
    orderOf x = Nat.gcd (lengths s₀) (Nat.card K - 1) ∧ x ^ lengths s₀ = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let h := Nat.gcd (lengths s₀) (Nat.card K - 1)
  have hd : h ∣ orderOf g := by
    rw [hg, Nat.card_units]
    exact Nat.gcd_dvd_right _ _
  have hx : orderOf (g ^ (orderOf g / h)) = h :=
    orderOf_pow_orderOf_div (by rw [hg]; exact Nat.card_pos.ne') hd
  refine ⟨g ^ (orderOf g / h), hx, ?_⟩
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hx]
  exact Nat.gcd_dvd_left _ _

theorem unit_order_coprime (x : Kˣ) : p.Coprime (orderOf x) := by
  let : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨f, _, hf⟩ := FiniteField.card K p
  have hcard : Nat.card K = p ^ (f : ℕ) := by
    simpa only [Nat.card_eq_fintype_card] using hf
  have hpdiv : p ∣ Nat.card K := by
    rw [hcard]
    exact dvd_pow_self p f.ne_zero
  have hcop : p.Coprime (Nat.card K - 1) := by
    apply Nat.Coprime.of_dvd_left hpdiv
    exact (Nat.coprime_self_sub_right (Nat.card_pos : 0 < Nat.card K)).mpr (by simp)
  apply Nat.Coprime.of_dvd_right (orderOf_dvd_natCard x)
  simpa only [Nat.card_units] using hcop

theorem normalImage_isPGroup : IsPGroup p (normalImage K lengths) := by
  let : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hu := WeightedUnipotentSubgroupsR2.isPGroup_unitSubgroup K p (weights lengths) 1 (by decide)
  have hn := hu.to_subgroup (CenteredUnipotentHeisenbergR2.normal K lengths)
  exact hn.of_equiv (ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths))

include p in
theorem normalImage_order_coprime (hs₀ : 0 < lengths s₀) (x : Kˣ)
    (hx : x ^ lengths s₀ = 1) :
    (Nat.card (normalImage K lengths)).Coprime (orderOf (special K lengths s₀ x hx)) := by
  obtain ⟨e, he⟩ := (normalImage_isPGroup K lengths p).exists_card_eq
  rw [he, special_order K lengths s₀ hs₀ x hx]
  exact (unit_order_coprime K p x).pow_left e

end Feit.CenteredLinearScalarCoprimeR5
