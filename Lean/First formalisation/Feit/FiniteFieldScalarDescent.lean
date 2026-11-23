import Feit.E7FiniteFieldClosureObstruction

/-! Exact scalar and unit descent from q-Frobenius fixed points. The scalar
criterion is proved from the actual splitting and root list of X^q-X over
the finite base field, not supplied as a descent premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice
open Polynomial

variable (k : Type*) [Field k] [Fintype k]

theorem finiteField_pow_fixed_iff {L : Type*} [Field L] [Algebra k L] (x : L) :
    x ^ Fintype.card k = x ↔ ∃ a : k, algebraMap k L a = x := by
  have hs : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
  constructor
  · intro hx
    apply hs.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card)
    simp [Polynomial.IsRoot, hx]
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

theorem finiteFieldClosure_scalar_fixed_iff (x : AlgebraicClosure k) :
    finiteFieldClosureFrobenius k x = x ↔
      ∃ a : k, algebraMap k (AlgebraicClosure k) a = x :=
  finiteField_pow_fixed_iff k x

def finiteClosureFixedUnits : Subgroup (AlgebraicClosure k)ˣ where
  carrier := {u | Units.map (finiteFieldClosureFrobenius k).toMonoidHom u = u}
  one_mem' := map_one _
  mul_mem' hu hv := by
    change Units.map _ (_ * _) = _ * _
    rw [map_mul, hu, hv]
  inv_mem' hu := by
    change Units.map _ _⁻¹ = _⁻¹
    exact (map_inv (Units.map (finiteFieldClosureFrobenius k).toMonoidHom) _).trans
      (congrArg Inv.inv hu)

def finiteClosureUnitMap : kˣ →* finiteClosureFixedUnits k where
  toFun u := ⟨Units.map (algebraMap k (AlgebraicClosure k)).toMonoidHom u, by
    apply Units.ext
    change (algebraMap k (AlgebraicClosure k) (u : k)) ^ Fintype.card k =
      algebraMap k (AlgebraicClosure k) (u : k)
    rw [← map_pow, FiniteField.pow_card]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' u v := by apply Subtype.ext; exact map_mul _ _ _

theorem finiteClosureUnitMap_injective : Function.Injective (finiteClosureUnitMap k) := by
  intro u v h
  apply Units.ext
  apply (algebraMap k (AlgebraicClosure k)).injective
  exact congrArg (fun a : finiteClosureFixedUnits k => (a.1 : AlgebraicClosure k)) h

theorem finiteClosureUnitMap_surjective : Function.Surjective (finiteClosureUnitMap k) := by
  intro u
  have hf : finiteFieldClosureFrobenius k (u.1 : AlgebraicClosure k) = u.1 :=
    congrArg (fun v : (AlgebraicClosure k)ˣ => (v : AlgebraicClosure k)) u.2
  obtain ⟨a, ha⟩ := (finiteFieldClosure_scalar_fixed_iff k _).mp hf
  have ha0 : a ≠ 0 := by
    intro h
    apply u.1.ne_zero
    rw [h, map_zero] at ha
    exact ha.symm
  refine ⟨Units.mk0 a ha0, ?_⟩
  apply Subtype.ext
  apply Units.ext
  exact ha

/-- Actual scalar descent on units, with forward map induced by algebraMap. -/
def finiteClosureUnitEquiv : kˣ ≃* finiteClosureFixedUnits k :=
  MulEquiv.ofBijective (finiteClosureUnitMap k)
    ⟨finiteClosureUnitMap_injective k, finiteClosureUnitMap_surjective k⟩

@[simp] theorem finiteClosureUnitEquiv_apply (u : kˣ) :
    (finiteClosureUnitEquiv k u).1 =
      Units.map (algebraMap k (AlgebraicClosure k)).toMonoidHom u := rfl

end Feit.E7CoordinateLattice
