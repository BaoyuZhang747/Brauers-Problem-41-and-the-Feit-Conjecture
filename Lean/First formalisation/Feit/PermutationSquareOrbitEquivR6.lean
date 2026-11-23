import Feit.PermutationSquareOrbitsR6

/-! Naturality of the actual square-orbit fold under a commuting permutation,
including its literal bounded-degree lift. These apply to actual scalar
multiplication when it commutes with the eigenvalue Frobenius permutation. -/

noncomputable section
open scoped Classical
namespace Feit.PermutationSquareOrbitEquivR6
open Function BoundedPermutationOrbitsR3 PermutationSquareOrbitsR6

variable {X : Type*} (f e : Equiv.Perm X) (hc : Commute f e)

include hc

theorem sameCycle_map (x y : X) (h : f.SameCycle x y) : f.SameCycle (e x) (e y) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,congrArg (fun g : Equiv.Perm X => g x) (hc.zpow_left z).eq⟩

def orbitMap : Orbits f → Orbits f :=
  Quotient.map e (sameCycle_map f e hc)

@[simp] theorem orbitMap_mk (x : X) : orbitMap f e hc (Quotient.mk _ x)=Quotient.mk _ (e x) := rfl

def orbitEquiv : Orbits f ≃ Orbits f where
  toFun := orbitMap f e hc
  invFun := orbitMap f e⁻¹ hc.inv_right
  left_inv o := by
    induction o using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (e.symm_apply_apply x)
  right_inv o := by
    induction o using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (e.apply_symm_apply x)

theorem period_map (x : X) : minimalPeriod f (e x)=minimalPeriod f x := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  have he : (f^n) (e x)=e ((f^n) x) :=
    congrArg (fun g : Equiv.Perm X => g x) (hc.pow_left n).eq
  simp only [IsPeriodicPt,IsFixedPt,← Equiv.Perm.coe_pow,he,e.injective.eq_iff]

theorem orbit_degree_map (o : Orbits f) : orbitDegree f (orbitMap f e hc o)=orbitDegree f o := by
  induction o using Quotient.inductionOn with
  | h x => exact period_map f e hc x

theorem fold_equivariant (o : Orbits (f^2)) :
    fold f (orbitMap (f^2) e (hc.pow_left 2) o)=orbitMap f e hc (fold f o) := by
  induction o using Quotient.inductionOn with
  | h x => rfl

def fiberEquiv (o : Orbits f) :
    {q : Orbits (f^2) // fold f q=o} ≃
      {q : Orbits (f^2) // fold f q=orbitMap f e hc o} where
  toFun q := ⟨orbitMap (f^2) e (hc.pow_left 2) q.val,
    (fold_equivariant f e hc q.val).trans (congrArg (orbitMap f e hc) q.property)⟩
  invFun q := ⟨orbitMap (f^2) e⁻¹ (hc.pow_left 2).inv_right q.val,by
    rw [fold_equivariant f e⁻¹ hc.inv_right,q.property]
    exact (orbitEquiv f e hc).left_inv o⟩
  left_inv q := Subtype.ext ((orbitEquiv (f^2) e (hc.pow_left 2)).left_inv q.val)
  right_inv q := Subtype.ext ((orbitEquiv (f^2) e (hc.pow_left 2)).right_inv q.val)

omit e hc in
theorem fold_degree_le (o : Orbits (f^2)) :
    orbitDegree f (fold f o)≤2*orbitDegree (f^2) o := by
  have he := orbit_degree f o
  have hg : Nat.gcd (orbitDegree f (fold f o)) 2≤2 := Nat.gcd_le_right _ (by decide)
  have hm := Nat.div_mul_cancel (Nat.gcd_dvd_left (orbitDegree f (fold f o)) 2)
  rw [← he] at hm
  calc
    _ = orbitDegree (f^2) o * Nat.gcd (orbitDegree f (fold f o)) 2 := hm.symm
    _ ≤ orbitDegree (f^2) o * 2 := Nat.mul_le_mul_left _ hg
    _ = 2*orbitDegree (f^2) o := Nat.mul_comm _ _

omit e hc in
theorem fold_degree_pos (o : Orbits (f^2)) (ho : 0<orbitDegree (f^2) o) :
    0<orbitDegree f (fold f o) := by
  have he := orbit_degree f o
  have hd := Nat.div_le_self (orbitDegree f (fold f o)) (Nat.gcd (orbitDegree f (fold f o)) 2)
  omega

omit e hc in
def boundedFold (n : ℕ) (o : BoundedOrbits (f^2) n) : BoundedOrbits f (2*n) :=
  ⟨fold f o.val,fold_degree_pos f o.val o.property.1,
    (fold_degree_le f o.val).trans (Nat.mul_le_mul_left 2 o.property.2)⟩

omit e hc in
@[simp] theorem boundedFold_val (n : ℕ) (o : BoundedOrbits (f^2) n) :
    (boundedFold f n o).val=fold f o.val := rfl

end Feit.PermutationSquareOrbitEquivR6
