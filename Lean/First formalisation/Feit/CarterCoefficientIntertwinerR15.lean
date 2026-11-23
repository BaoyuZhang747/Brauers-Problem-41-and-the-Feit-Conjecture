import Feit.InflatedCarterThetaR14

/-! The actual coefficient intertwiner times the Carter average is an
endomorphism of the original coinduced representation. Landing is derived
from the original Levi/radical decomposition and the coefficient covariance.
Existence, nonvanishing, support-basis identification and Hecke relations are
separate obligations; none is supplied as a conclusion hypothesis here. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterCoefficientIntertwinerR15
open ParabolicLeviProjectionR13 RadicalAverageTranslationR14
open RadicalAverageProductCompositionR14 RadicalSemilinearReturnR13

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L V)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))

def inverseLeviAction : MulAut L :=
  L.normalizerMonoidHom ⟨n⁻¹, (Subgroup.normalizer (L : Set G)).inv_mem hn⟩

theorem inverseLeviAction_val (l : L) :
    (inverseLeviAction L n hn l : G) = n⁻¹ * (l : G) * n := by
  change n⁻¹ * (l : G) * (n⁻¹)⁻¹ = _
  rw [inv_inv]

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "CP" => Representation.coindV P.subtype ρP
local notation "RP" => Representation.coind P.subtype ρP

theorem theta_radical_invariant (f : G → V) (u : U) (x : G) :
    theta (K := K) U n f ((u : G) * x) = theta (K := K) U n f x := by
  change (Nat.card U : K)⁻¹ • radical (K := K) U (translate n f) ((u : G) * x) = _
  rw [CoinducedRadicalFieldR13.sum_radical_invariant]
  rfl

theorem theta_levi (f : CP) (l : L) (x : G) :
    theta (K := K) U n f.val ((l : G) * x) =
      ρ (inverseLeviAction L n hn l) (theta (K := K) U n f.val x) := by
  let hnorm := hLP.trans (Subgroup.le_normalizer_of_normal_subgroupOf hUP)
  let e : U ≃ U := (U.normalizerMonoidHom ⟨(l : G), hnorm l.property⟩).toEquiv
  have he (u : U) : (e u : G) = (l : G) * (u : G) * (l : G)⁻¹ := rfl
  rw [theta_apply, theta_apply, map_smul, map_sum]
  apply congrArg (fun v : V => (Nat.card U : K)⁻¹ • v)
  calc
    _ = ∑ u : U, f.val (n⁻¹ * (e u : G) * ((l : G) * x)) :=
      (Equiv.sum_comp e (fun u : U => f.val (n⁻¹ * (u : G) * ((l : G) * x)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [he]
      have hx : n⁻¹ * ((l : G) * (u : G) * (l : G)⁻¹) * ((l : G) * x) =
          (inverseLeviAction L n hn l : G) * (n⁻¹ * (u : G) * x) := by
        rw [inverseLeviAction_val]
        group
      rw [hx]
      have hf := f.property (Subgroup.inclusion hLP (inverseLeviAction L n hn l))
        (n⁻¹ * (u : G) * x)
      change f.val ((inverseLeviAction L n hn l : G) * (n⁻¹ * (u : G) * x)) =
        ρP (Subgroup.inclusion hLP (inverseLeviAction L n hn l))
          (f.val (n⁻¹ * (u : G) * x)) at hf
      rw [inflate_levi] at hf
      exact hf

def coefficientTheta (T : Module.End K V) : Module.End K (G → V) :=
  (T.compLeft G).comp (theta U n)

variable (T : Module.End K V)
  (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))

include hn hT in
theorem coefficientTheta_mem (f : CP) :
    coefficientTheta U n T f.val ∈ Representation.coindV P.subtype ρP := by
  intro p x
  obtain ⟨l, u, hp⟩ := hfactor p
  have hp' : p = Subgroup.inclusion hLP l * Subgroup.inclusion hUP u := Subtype.ext hp
  change T (theta (K := K) U n f.val ((p : G) * x)) =
    ρP p (T (theta (K := K) U n f.val x))
  rw [hp, mul_assoc, theta_levi P L U hLP hUP hdis hfactor ρ n hn,
    theta_radical_invariant, hT, hp', map_mul, inflate_levi, inflate_radical, mul_one]

def coefficientThetaMap : Representation.IntertwiningMap RP RP where
  toLinearMap := ((coefficientTheta U n T).comp
    (Representation.coindV P.subtype ρP).subtype).codRestrict _
      (coefficientTheta_mem P L U hLP hUP hdis hfactor ρ n hn T hT)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change T ((Nat.card U : K)⁻¹ • ∑ u : U,
      f.val ((n⁻¹ * ((u : G)⁻¹ * x)) * g)) =
        T ((Nat.card U : K)⁻¹ • ∑ u : U,
          f.val (n⁻¹ * ((u : G)⁻¹ * (x * g))))
    simp only [mul_assoc]

theorem coefficientThetaMap_apply (f : CP) (x : G) :
    (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT f).val x =
      T (theta (K := K) U n f.val x) := rfl

theorem coefficientThetaMap_eq_smul (S : Module.End K V)
    (hS : ∀ (l : L) (v : V), S (ρ (inverseLeviAction L n hn l) v) = ρ l (S v))
    (c : K) (hST : S = c • T) :
    coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn S hS =
      c • coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change S (theta (K := K) U n f.val x) = c • T (theta (K := K) U n f.val x)
  exact congrArg (fun F : Module.End K V => F (theta (K := K) U n f.val x)) hST

end Feit.CarterCoefficientIntertwinerR15
