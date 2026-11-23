import Feit.CarterCoefficientIntertwinerR15
import Feit.CoinducedCoefficientComparisonR13

/-! The same lower representation equivalence carries the actual coefficient
average to its literal conjugate on the same original coinduced carrier.
Coefficient covariance is derived; no operator compatibility is assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterCoefficientComparisonR18
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open CoinducedCoefficientComparisonR13 RadicalAverageTranslationR14

variable {K G V W : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem theta_linear (e : V →ₗ[K] W) (U : Subgroup G) (n : G)
    (f : G → V) (x : G) :
    e (theta (K := K) U n f x) = theta (K := K) U n (fun y => e (f y)) x := by
  simp only [theta_apply, map_smul, map_sum]

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (ρ : Representation K L V) (σ : Representation K L W)
  (e : Representation.Equiv ρ σ)

def coefficientUnit (S : (Module.End K V)ˣ) : (Module.End K W)ˣ :=
  Units.map (e.toLinearEquiv.conjAlgEquiv K).toMonoidHom S

theorem coefficientUnit_val (S : (Module.End K V)ˣ) :
    (coefficientUnit L ρ σ e S : Module.End K W) =
      e.toLinearEquiv.conj (S : Module.End K V) := rfl

def coinducedEquiv :
    Representation.Equiv
      (Representation.coind P.subtype (inflate P L U hLP hUP hdis hfactor ρ))
      (Representation.coind P.subtype (inflate P L U hLP hUP hdis hfactor σ)) :=
  inflatedEquiv P (projection P L U hLP hUP hdis hfactor) ρ σ e

theorem coinducedEquiv_apply
    (f : Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ))
    (x : G) :
    (coinducedEquiv P L U hLP hUP hdis hfactor ρ σ e f).val x = e (f.val x) := rfl

variable (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (T : Module.End K V)
  (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))

include hT in
theorem coefficient_covariance (l : L) (w : W) :
    e.toLinearEquiv.conj T (σ (inverseLeviAction L n hn l) w) =
      σ l (e.toLinearEquiv.conj T w) := by
  change e (T (e.symm (σ (inverseLeviAction L n hn l) w))) =
    σ l (e (T (e.symm w)))
  have hi : e.symm (σ (inverseLeviAction L n hn l) w) =
      ρ (inverseLeviAction L n hn l) (e.symm w) := by
    exact LinearMap.congr_fun (e.symm.isIntertwining' (inverseLeviAction L n hn l)) w
  have ho (v : V) : e (ρ l v) = σ l (e v) := by
    exact LinearMap.congr_fun (e.isIntertwining' l) v
  rw [hi, hT, ho]

local notation "E" => coinducedEquiv P L U hLP hUP hdis hfactor ρ σ e
local notation "Aρ" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT)
local notation "Aσ" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor σ n hn
    (e.toLinearEquiv.conj T) (coefficient_covariance L ρ σ e n hn T hT))

theorem coefficientTheta_natural
    (f : Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ)) :
    E (Aρ f) = Aσ (E f) := by
  apply Subtype.ext
  funext x
  change e (T (theta (K := K) U n f.val x)) =
    e (T (e.symm (theta (K := K) U n (fun y => e (f.val y)) x)))
  have ht : theta (K := K) U n (fun y => e (f.val y)) x =
      e (theta (K := K) U n f.val x) := by
    exact (theta_linear e.toLinearEquiv.toLinearMap U n f.val x).symm
  rw [ht, Representation.Equiv.symm_apply_apply]

theorem coefficientTheta_conjugate :
    (E).toLinearEquiv.conj Aρ = Aσ := by
  apply LinearMap.ext
  intro f
  change E (Aρ ((E).symm f)) = Aσ f
  calc
    E (Aρ ((E).symm f)) = Aσ (E ((E).symm f)) :=
      coefficientTheta_natural P L U hLP hUP hdis hfactor ρ σ e n hn T hT ((E).symm f)
    _ = Aσ f := by rw [Representation.Equiv.apply_symm_apply]

end Feit.CarterCoefficientComparisonR18
