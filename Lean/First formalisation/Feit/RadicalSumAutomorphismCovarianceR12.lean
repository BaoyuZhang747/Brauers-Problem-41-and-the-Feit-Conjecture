import Feit.FiniteFunctionRadicalTraceR12
import Mathlib.Algebra.Group.End

/-! Covariance of the actual radical sums under inverse pullback on the
original group and the original coefficient linear map. The result does
not require a supplied intertwining equation for the sums. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalSumAutomorphismCovarianceR12
open FiniteFunctionRadicalTraceR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

def transport (a : MulAut G) (q : Module.End ℂ V) : Module.End ℂ (G → V) where
  toFun f x := q (f (a.symm x))
  map_add' f g := by funext x; exact q.map_add _ _
  map_smul' c f := by funext x; exact q.map_smul c _

theorem transport_apply (a : MulAut G) (q : Module.End ℂ V) (f : G → V) (x : G) :
    transport a q f x = q (f (a.symm x)) := rfl

theorem transport_conj_apply (h : G) (q : Module.End ℂ V) (f : G → V) (x : G) :
    transport (MulAut.conj h) q f x = q (f (h⁻¹ * x * h)) := by
  rw [transport_apply, MulAut.conj_symm_apply]

theorem transport_radical (a : MulAut G) (q : Module.End ℂ V) (U : Subgroup G) :
    (transport a q).comp (leftRadicalSum U) =
      (leftRadicalSum (U.map a.toMonoidHom)).comp (transport a q) := by
  apply LinearMap.ext
  intro f
  funext x
  change q (∑ u : U, f ((u : G)⁻¹ * a.symm x)) =
    ∑ z : U.map a.toMonoidHom, q (f (a.symm ((z : G)⁻¹ * x)))
  rw [map_sum]
  apply Fintype.sum_equiv (a.subgroupMap U).toEquiv
  intro u
  change q (f ((u : G)⁻¹ * a.symm x)) =
    q (f (a.symm ((a (u : G))⁻¹ * x)))
  rw [map_mul, map_inv, a.symm_apply_apply]

theorem transport_radical_of_map_eq (a : MulAut G) (q : Module.End ℂ V)
    (U W : Subgroup G) (hU : U.map a.toMonoidHom = W) :
    (transport a q).comp (leftRadicalSum U) =
      (leftRadicalSum W).comp (transport a q) := by
  simpa only [hU] using transport_radical a q U

theorem transport_normalized_radical (a : MulAut G) (q : Module.End ℂ V)
    (U W : Subgroup G) (hU : U.map a.toMonoidHom = W) (c : ℂ) :
    (transport a q).comp (c • leftRadicalSum U) =
      (c • leftRadicalSum W).comp (transport a q) := by
  rw [LinearMap.comp_smul, LinearMap.smul_comp,
    transport_radical_of_map_eq a q U W hU]

theorem family_covariance {H I : Type*} [Group H]
    (a : H →* MulAut G) (q : H → Module.End ℂ V)
    (U : I → Subgroup G) (s : H → I → I)
    (hU : ∀ h i, (U i).map (a h).toMonoidHom = U (s h i))
    (h : H) (i : I) (c : ℂ) :
    (transport (a h) (q h)).comp (c • leftRadicalSum (U i)) =
      (c • leftRadicalSum (U (s h i))).comp (transport (a h) (q h)) :=
  transport_normalized_radical (a h) (q h) (U i) (U (s h i)) (hU h i) c

end Feit.RadicalSumAutomorphismCovarianceR12
