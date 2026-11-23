import Feit.RadicalAverageProductCompositionR14

/-! Literal representative translations and Carter's reduced subgroup average.
Composition is derived from the actual conjugation bijection and subgroup
product geometry; no gallery identity or coefficient intertwiner is assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalAverageTranslationR14
open RadicalAverageProductCompositionR14 RadicalSemilinearReturnR13

variable {K G M : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup M] [Module K M]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

def translate (n : G) : Module.End K (G → M) where
  toFun f x := f (n⁻¹ * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_apply (n : G) (f : G → M) (x : G) :
    translate (K := K) n f x = f (n⁻¹ * x) := rfl

theorem translate_comp (n m : G) :
    (translate (K := K) (M := M) n).comp (translate m) = translate (n * m) := by
  apply LinearMap.ext
  intro f
  funext x
  change f (m⁻¹ * (n⁻¹ * x)) = f ((n * m)⁻¹ * x)
  simp only [mul_inv_rev, mul_assoc]

theorem card_conjugate (n : G) (H : Subgroup G) :
    Nat.card (H.map (MulAut.conj n).toMonoidHom) = Nat.card H :=
  (Nat.card_congr ((MulAut.conj n).subgroupMap H).toEquiv).symm

theorem translate_radical (n : G) (H : Subgroup G) :
    (translate (K := K) (M := M) n).comp (radical H) =
      (radical (H.map (MulAut.conj n).toMonoidHom)).comp (translate n) := by
  apply LinearMap.ext
  intro f
  funext x
  change (∑ u : H, f ((u : G)⁻¹ * (n⁻¹ * x))) =
    ∑ z : H.map (MulAut.conj n).toMonoidHom, f (n⁻¹ * ((z : G)⁻¹ * x))
  apply Fintype.sum_equiv ((MulAut.conj n).subgroupMap H).toEquiv
  intro u
  change f ((u : G)⁻¹ * (n⁻¹ * x)) = f (n⁻¹ * (((MulAut.conj n) (u : G))⁻¹ * x))
  apply congrArg f
  rw [MulAut.conj_apply]
  group

theorem translate_average (n : G) (H : Subgroup G) :
    (translate (K := K) (M := M) n).comp (average H) =
      (average (H.map (MulAut.conj n).toMonoidHom)).comp (translate n) := by
  unfold average
  rw [LinearMap.comp_smul, LinearMap.smul_comp, translate_radical, card_conjugate]

def theta (H : Subgroup G) (n : G) : Module.End K (G → M) :=
  (average H).comp (translate n)

theorem theta_apply (H : Subgroup G) (n : G) (f : G → M) (x : G) :
    theta (K := K) H n f x =
      (Nat.card H : K)⁻¹ • ∑ u : H, f (n⁻¹ * (u : G) * x) := by
  change (Nat.card H : K)⁻¹ • (∑ u : H, f (n⁻¹ * ((u : G)⁻¹ * x))) = _
  apply congrArg (fun v : M => (Nat.card H : K)⁻¹ • v)
  apply Fintype.sum_equiv (Equiv.inv H)
  intro u
  change f (n⁻¹ * ((u : G)⁻¹ * x)) = f (n⁻¹ * ((u⁻¹ : H) : G) * x)
  simp only [Subgroup.coe_inv, mul_assoc]

theorem theta_comp (U V W : Subgroup G) (n m : G)
    (hUW : U ≤ W) (hVW : V.map (MulAut.conj n).toMonoidHom ≤ W)
    (hVU : V.map (MulAut.conj n).toMonoidHom ⊓ U = ⊥)
    (hfactor : ∀ w : W, ∃ v : V.map (MulAut.conj n).toMonoidHom,
      ∃ u : U, (w : G) = (v : G) * (u : G)) :
    (theta (K := K) (M := M) U n).comp (theta V m) = theta W (n * m) := by
  unfold theta
  calc
    _ = (average U).comp (((translate n).comp (average V)).comp (translate m)) := rfl
    _ = (average U).comp
        (((average (V.map (MulAut.conj n).toMonoidHom)).comp (translate n)).comp
          (translate m)) := by rw [translate_average]
    _ = ((average U).comp (average (V.map (MulAut.conj n).toMonoidHom))).comp
        ((translate n).comp (translate m)) := rfl
    _ = _ := by
      rw [average_comp_reverse (V.map (MulAut.conj n).toMonoidHom) U W
        hVW hUW hVU hfactor, translate_comp]

end Feit.RadicalAverageTranslationR14
