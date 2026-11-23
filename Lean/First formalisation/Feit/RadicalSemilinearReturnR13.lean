import Feit.CoinducedSemilinearReturnR13
import Feit.RadicalSumAutomorphismCovarianceR12

/-! Coefficient-field versions of the literal radical and inverse-pullback
formulas. A single lower semilinear return gives the SAME scalar in both
branches of the upper formula; rational normalization needs no extra input. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalSemilinearReturnR13
open CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

def radical (U : Subgroup G) : Module.End K (G → V) where
  toFun f x := ∑ u : U, f ((u : G)⁻¹ * x)
  map_add' f g := by funext x; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

def transport (a : MulAut G) (q : Module.End K V) : Module.End K (G → V) where
  toFun f x := q (f (a.symm x))
  map_add' f g := by funext x; exact q.map_add _ _
  map_smul' c f := by funext x; exact q.map_smul c _

def upperRaw (U : Subgroup G) (k : ℕ) (a : MulAut G)
    (q : Module.End K V) (ε : Bool) : Module.End K (G → V) :=
  if ε then ((k : K)⁻¹ • radical (K := K) U).comp (transport a q) else transport a q

variable (γ : K ≃+* K) (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)

theorem pointwise_radical (U : Subgroup G) (f : G → V) :
    pointwise γ T (radical (K := K) U f) = radical (K := K) U (pointwise γ T f) := by
  funext x
  change T (∑ u : U, f ((u : G)⁻¹ * x)) = ∑ u : U, T (f ((u : G)⁻¹ * x))
  exact map_sum T _ _

theorem pointwise_normalized_radical (U : Subgroup G) (k : ℕ) (f : G → V) :
    pointwise γ T (((k : K)⁻¹ • radical (K := K) U) f) =
      ((k : K)⁻¹ • radical (K := K) U) (pointwise γ T f) := by
  funext x
  change T ((k : K)⁻¹ • ∑ u : U, f ((u : G)⁻¹ * x)) =
    (k : K)⁻¹ • ∑ u : U, T (f ((u : G)⁻¹ * x))
  rw [T.map_smulₛₗ, map_sum]
  simp only [map_inv₀, map_natCast]

theorem pointwise_transport (a : MulAut G) (q : Module.End K V) (c : K)
    (hq : ∀ v, T (q v) = c • q (T v)) (f : G → V) :
    pointwise γ T (transport a q f) = c • transport a q (pointwise γ T f) := by
  funext x
  exact hq (f (a.symm x))

theorem upperRaw_return (U : Subgroup G) (k : ℕ) (a : MulAut G)
    (q : Module.End K V) (ε : Bool) (c : K)
    (hq : ∀ v, T (q v) = c • q (T v)) (f : G → V) :
    pointwise γ T (upperRaw U k a q ε f) =
      c • upperRaw U k a q ε (pointwise γ T f) := by
  cases ε with
  | false => exact pointwise_transport γ T a q c hq f
  | true =>
    change pointwise γ T (((k : K)⁻¹ • radical (K := K) U) (transport a q f)) =
      c • (((k : K)⁻¹ • radical (K := K) U) (transport a q (pointwise γ T f)))
    rw [pointwise_normalized_radical, pointwise_transport γ T a q c hq]
    exact (((k : K)⁻¹ • radical (K := K) U) : Module.End K (G → V)).map_smul c _

theorem upperRaw_family_return {H : Type*} (U : Subgroup G) (k : ℕ)
    (a : H → MulAut G) (q : H → Module.End K V) (s : H → Bool) (v : H → Kˣ)
    (hq : ∀ h x, T (q h x) = (v h : K) • q h (T x)) (h : H) (f : G → V) :
    pointwise γ T (upperRaw U k (a h) (q h) (s h) f) =
      (v h : K) • upperRaw U k (a h) (q h) (s h) (pointwise γ T f) :=
  upperRaw_return γ T U k (a h) (q h) (s h) (v h : K) (hq h) f

section ComplexFormula
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem radical_complex (U : Subgroup G) :
    radical (K := ℂ) (V := W) U = FiniteFunctionRadicalTraceR12.leftRadicalSum U := rfl

theorem transport_complex (a : MulAut G) (q : Module.End ℂ W) :
    transport a q = RadicalSumAutomorphismCovarianceR12.transport a q := rfl

end ComplexFormula
end Feit.RadicalSemilinearReturnR13
