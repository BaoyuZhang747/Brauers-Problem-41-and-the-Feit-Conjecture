import Feit.CoinducedAutomorphismTransportR13
import Feit.RadicalSemilinearReturnR13

/-! The actual inverse-pullback transport over the coefficient field restricts
 to the coinduced carriers and has an explicit inverse. The subgroup equivalence
 is the same one used for the original complex carriers. -/
noncomputable section
open scoped Classical
namespace Feit.CoinducedCoefficientTransportR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv subgroupEquiv_val)
open RadicalSemilinearReturnR13 (transport)

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

variable (a : MulAut G) (P Q : Subgroup G) (hPQ : P.map a.toMonoidHom = Q)
  (ρP : Representation K P V) (ρQ : Representation K Q V)

theorem transport_mem (q : Module.End K V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v))
    (f : Representation.coindV P.subtype ρP) :
    transport a q f.val ∈ Representation.coindV Q.subtype ρQ := by
  intro s x
  obtain ⟨p, rfl⟩ := (subgroupEquiv a P Q hPQ).surjective s
  change q (f.val (a.symm ((subgroupEquiv a P Q hPQ p : G) * x))) =
    ρQ (subgroupEquiv a P Q hPQ p) (q (f.val (a.symm x)))
  rw [subgroupEquiv_val, map_mul, a.symm_apply_apply]
  have hp : f.val ((p : G) * a.symm x) = ρP p (f.val (a.symm x)) :=
    f.property p (a.symm x)
  rw [hp]
  exact hq p _

def map (q : Module.End K V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v)) :
    Representation.coindV P.subtype ρP →ₗ[K] Representation.coindV Q.subtype ρQ :=
  ((transport a q).comp (Representation.coindV P.subtype ρP).subtype).codRestrict _
    (transport_mem a P Q hPQ ρP ρQ q hq)

theorem map_apply (q : Module.End K V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v))
    (f : Representation.coindV P.subtype ρP) (x : G) :
    (map a P Q hPQ ρP ρQ q hq f).val x = q (f.val (a.symm x)) := rfl

theorem map_right (q : Module.End K V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v))
    (g : G) (f : Representation.coindV P.subtype ρP) :
    map a P Q hPQ ρP ρQ q hq (Representation.coind P.subtype ρP g f) =
      Representation.coind Q.subtype ρQ (a g) (map a P Q hPQ ρP ρQ q hq f) := by
  apply Subtype.ext
  funext x
  change q (f.val (a.symm x * g)) = q (f.val (a.symm (x * a g)))
  rw [map_mul, a.symm_apply_apply]

def intertwiner (q : Module.End K V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v)) :
    (Representation.coind P.subtype ρP).IntertwiningMap
      ((Representation.coind Q.subtype ρQ).comp a.toMonoidHom) where
  toLinearMap := map a P Q hPQ ρP ρQ q hq
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    exact map_right a P Q hPQ ρP ρQ q hq g f

theorem inverse_mem (q : V ≃ₗ[K] V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v))
    (f : Representation.coindV Q.subtype ρQ) :
    (fun x => q.symm (f.val (a x))) ∈ Representation.coindV P.subtype ρP := by
  intro p x
  change q.symm (f.val (a ((p : G) * x))) = ρP p (q.symm (f.val (a x)))
  rw [map_mul]
  have hp : f.val (a (p : G) * a x) =
      ρQ (subgroupEquiv a P Q hPQ p) (f.val (a x)) := by
    simpa only [Subgroup.subtype_apply, subgroupEquiv_val] using
      f.property (subgroupEquiv a P Q hPQ p) (a x)
  rw [hp]
  apply q.injective
  rw [q.apply_symm_apply]
  simpa only [q.apply_symm_apply] using (hq p (q.symm (f.val (a x)))).symm

def equiv (q : V ≃ₗ[K] V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v)) :
    Representation.Equiv (Representation.coind P.subtype ρP)
      ((Representation.coind Q.subtype ρQ).comp a.toMonoidHom) where
  toLinearEquiv :=
    { toLinearMap := map a P Q hPQ ρP ρQ q.toLinearMap hq
      invFun f := ⟨fun x => q.symm (f.val (a x)), inverse_mem a P Q hPQ ρP ρQ q hq f⟩
      left_inv f := by
        apply Subtype.ext
        funext x
        change q.symm (q (f.val (a.symm (a x)))) = f.val x
        rw [a.symm_apply_apply, q.symm_apply_apply]
      right_inv f := by
        apply Subtype.ext
        funext x
        change q (q.symm (f.val (a (a.symm x)))) = f.val x
        rw [a.apply_symm_apply, q.apply_symm_apply] }
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    exact map_right a P Q hPQ ρP ρQ q.toLinearMap hq g f

theorem equiv_apply (q : V ≃ₗ[K] V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v))
    (f : Representation.coindV P.subtype ρP) (x : G) :
    (equiv a P Q hPQ ρP ρQ q hq f).val x = q (f.val (a.symm x)) := rfl

theorem equiv_symm_apply (q : V ≃ₗ[K] V)
    (hq : ∀ (p : P) (v : V), q (ρP p v) =
      ρQ (subgroupEquiv a P Q hPQ p) (q v))
    (f : Representation.coindV Q.subtype ρQ) (x : G) :
    ((equiv a P Q hPQ ρP ρQ q hq).symm f).val x = q.symm (f.val (a x)) := rfl

end Feit.CoinducedCoefficientTransportR13
