import Feit.RadicalThetaReductionR14
import Feit.CoinducedCarterTranslationR14
import Feit.ParabolicLeviProjectionR13

/-! The reduced Carter average on the original inflated coinduced carrier.
Left radical invariance is derived from the actual Levi projection; landing
and right equivariance retain the same source representation and function. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.InflatedCarterThetaR14
open ParabolicLeviProjectionR13 RadicalAverageTranslationR14

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
variable (P L₀ U₀ : Subgroup G) (hL₀P : L₀ ≤ P) (hU₀P : U₀ ≤ P)
  (hdis₀ : L₀ ⊓ U₀ = ⊥)
  (hfactor₀ : ∀ p : P, ∃ l : L₀, ∃ u : U₀, (p : G) = l * u)
  [(U₀.subgroupOf P).Normal] (ρ : Representation K L₀ V)

theorem coind_left_invariant
    (f : Representation.coindV P.subtype (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ))
    (u : U₀) (x : G) : f.val ((u : G) * x) = f.val x := by
  have h := f.property (Subgroup.inclusion hU₀P u) x
  change f.val ((u : G) * x) =
    inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ (Subgroup.inclusion hU₀P u) (f.val x) at h
  rw [inflate_radical] at h
  exact h

variable [Fintype G] [CharZero K]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

variable (D H W : Subgroup G) (n : G)
  (hDW : D ≤ W) (hHW : H ≤ W) (hDH : D ⊓ H = ⊥)
  (hfactor : ∀ w : W, ∃ d : D, ∃ h : H, (w : G) = (d : G) * (h : G))
  (hconj : D.map (MulAut.conj n⁻¹).toMonoidHom ≤ U₀)

include hDW hHW hDH hfactor hconj in
theorem inflated_theta_reduction
    (f : Representation.coindV P.subtype (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ)) :
    theta (K := K) W n f.val = theta (K := K) H n f.val :=
  RadicalThetaReductionR14.theta_reduction D H W U₀ n hDW hHW hDH hfactor hconj f.val
    (coind_left_invariant P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ f)

section Landing
variable (Q L : Subgroup G) (ρQ : Representation K Q V)
  (hLP : L ≤ P.map (MulAut.conj n).toMonoidHom) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
  (hnorm : L ≤ Subgroup.normalizer (W : Set G))
  (hQfactor : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
  (hcommon : ∀ l : L, CoinducedCarterTranslationR14.conjugateRepresentation n P
    (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ) (Subgroup.inclusion hLP l) =
      ρQ (Subgroup.inclusion hLQ l))
  (hkernel : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)

include hDW hHW hDH hfactor hconj hLP hLQ hWQ hnorm hQfactor hcommon hkernel in
theorem reduced_theta_mem
    (f : Representation.coindV P.subtype (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ)) :
    theta (K := K) H n f.val ∈ Representation.coindV Q.subtype ρQ := by
  rw [← inflated_theta_reduction P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ
    D H W n hDW hHW hDH hfactor hconj f]
  exact CoinducedCarterTranslationR14.theta_mem n P Q L W
    (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ) ρQ
    hLP hLQ hWQ hnorm hQfactor hcommon hkernel f

def reducedThetaMap :
    (Representation.coind P.subtype (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ)).IntertwiningMap
      (Representation.coind Q.subtype ρQ) where
  toLinearMap := ((theta (K := K) H n).comp
    (Representation.coindV P.subtype (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ)).subtype).codRestrict _
      (reduced_theta_mem P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ D H W n
        hDW hHW hDH hfactor hconj Q L ρQ hLP hLQ hWQ hnorm hQfactor hcommon hkernel)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (Nat.card H : K)⁻¹ • (∑ h : H, f.val ((n⁻¹ * ((h : G)⁻¹ * x)) * g)) =
      (Nat.card H : K)⁻¹ • ∑ h : H, f.val (n⁻¹ * ((h : G)⁻¹ * (x * g)))
    simp only [mul_assoc]

theorem reducedThetaMap_apply
    (f : Representation.coindV P.subtype (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ)) (x : G) :
    (reducedThetaMap P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ D H W n
      hDW hHW hDH hfactor hconj Q L ρQ hLP hLQ hWQ hnorm hQfactor hcommon hkernel f).val x =
      (Nat.card H : K)⁻¹ • ∑ h : H, f.val (n⁻¹ * (h : G) * x) :=
  theta_apply (K := K) H n f.val x

theorem reducedThetaMap_eq_full :
    reducedThetaMap P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ D H W n
      hDW hHW hDH hfactor hconj Q L ρQ hLP hLQ hWQ hnorm hQfactor hcommon hkernel =
    CoinducedCarterTranslationR14.thetaMap n P Q L W
      (inflate P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ) ρQ
      hLP hLQ hWQ hnorm hQfactor hcommon hkernel := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change theta (K := K) H n f.val x = theta (K := K) W n f.val x
  exact congrFun (inflated_theta_reduction P L₀ U₀ hL₀P hU₀P hdis₀ hfactor₀ ρ
    D H W n hDW hHW hDH hfactor hconj f).symm x

end Landing
end Feit.InflatedCarterThetaR14
