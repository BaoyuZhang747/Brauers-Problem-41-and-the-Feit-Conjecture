import Feit.IntegralFunctionBasis
import Mathlib.LinearAlgebra.Span.Basic

/-! An injective map of function values preserves and reflects the precise
integer lattice-basis property. No span or independence premise is added
when transporting between a number field and its complex embedding. -/

noncomputable section
namespace Feit.IntegralFunctionBasis

universe u v w x y
variable {I : Type u} {J : Type v} {M : Type w} {N : Type x}
  [AddCommGroup M] [AddCommGroup N]

theorem isBasisOfLattice_map_iff (f : M →ₗ[ℤ] N) (hf : Function.Injective f)
    (a : I → M) (b : J → M) :
    IsBasisOfLattice (fun i => f (a i)) (fun j => f (b j)) ↔ IsBasisOfLattice a b := by
  have hli : LinearIndependent ℤ (fun i => f (a i)) ↔ LinearIndependent ℤ a :=
    f.linearIndependent_iff_of_injOn (fun _ _ _ _ h => hf h)
  have hspan : Submodule.span ℤ (Set.range (fun i => f (a i))) =
      Submodule.span ℤ (Set.range (fun j => f (b j))) ↔
      Submodule.span ℤ (Set.range a) = Submodule.span ℤ (Set.range b) := by
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def] using
      (Submodule.map_injective_of_injective hf).eq_iff
        (a := Submodule.span ℤ (Set.range a)) (b := Submodule.span ℤ (Set.range b))
  exact and_congr hli hspan

variable {D : Type y} {F K : Type*} [Field F] [Field K]

def mapValues (f : F →+* K) : (D → F) →ₗ[ℤ] (D → K) where
  toFun v d := f (v d)
  map_add' v w := by ext d; exact map_add f _ _
  map_smul' z v := by ext d; exact map_zsmul f z (v d)

theorem mapValues_injective (f : F →+* K) : Function.Injective (mapValues (D := D) f) := by
  have hzero (x : F) (hx : f x = 0) : x = 0 := by
    by_contra hne
    have h : (1 : K) = 0 := by
      calc
        (1 : K) = f (x * x⁻¹) := by rw [mul_inv_cancel₀ hne, map_one]
        _ = 0 := by rw [map_mul, hx, zero_mul]
    exact one_ne_zero h
  intro v w h
  funext d
  apply sub_eq_zero.mp
  apply hzero
  have hd : f (v d) = f (w d) := congrFun h d
  rw [map_sub, hd, sub_self]

theorem isBasisOfLattice_mapValues_iff (f : F →+* K)
    (a : I → D → F) (b : J → D → F) :
    IsBasisOfLattice (fun i d => f (a i d)) (fun j d => f (b j d)) ↔
      IsBasisOfLattice a b :=
  isBasisOfLattice_map_iff (mapValues f) (mapValues_injective f) a b

end Feit.IntegralFunctionBasis
