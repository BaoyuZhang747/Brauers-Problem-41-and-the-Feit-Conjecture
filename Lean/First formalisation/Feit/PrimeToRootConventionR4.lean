import Feit.DivisorTorusPairingR4
import Mathlib.GroupTheory.Torsion

/-! Restrict a given global prime-to-p root convention to actual finite
root groups. The global isomorphism is explicit source data; this module
does not construct it or identify an arbitrary finite generator with it. -/

noncomputable section
namespace Feit.PrimeToRootConventionR4

def primeToRoots (p : ℕ) (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ x ^ n = 1}
  one_mem' := ⟨1, by omega, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨n, hn, hnp, hx⟩ ⟨m, hm, hmp, hy⟩
    refine ⟨n*m, Nat.mul_pos hn hm, hnp.mul_left hmp, ?_⟩
    rw [mul_pow]
    have hx' : x ^ (n*m) = 1 := by rw [pow_mul, hx, one_pow]
    have hy' : y ^ (n*m) = 1 := by rw [Nat.mul_comm, pow_mul, hy, one_pow]
    rw [hx', hy', one_mul]
  inv_mem' := by
    rintro x ⟨n, hn, hnp, hx⟩
    exact ⟨n, hn, hnp, by rw [inv_pow, hx, inv_one]⟩

@[simp] theorem mem_primeToRoots (p : ℕ) {G : Type*} [CommGroup G] (x : G) :
    x ∈ primeToRoots p G ↔ ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ x ^ n = 1 := Iff.rfl

variable (L : Type*) [Field L] (p : ℕ)

/-- The datum fixed in the manuscript: an isomorphism of the actual
root-of-unity group with the actual complex prime-to-p root group. -/
abbrev Convention := CommGroup.torsion Lˣ ≃* primeToRoots p ℂˣ

def rootsToTorsion (n : ℕ) (hn : 0 < n) :
    rootsOfUnity n L →* CommGroup.torsion Lˣ where
  toFun x := ⟨x.val, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, x.property⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem rootsToTorsion_val (n : ℕ) (hn : 0 < n) (x : rootsOfUnity n L) :
    (rootsToTorsion L n hn x).val = x.val := rfl

def character (ψ : Convention L p) : CommGroup.torsion Lˣ →* ℂˣ :=
  (primeToRoots p ℂˣ).subtype.comp ψ.toMonoidHom

theorem character_injective (ψ : Convention L p) : Function.Injective (character L p ψ) :=
  Subtype.val_injective.comp ψ.injective

def rootsHom (ψ : Convention L p) (n : ℕ) (hn : 0 < n) :
    rootsOfUnity n L →* rootsOfUnity n ℂ where
  toFun x := ⟨character L p ψ (rootsToTorsion L n hn x), by
    change (character L p ψ (rootsToTorsion L n hn x)) ^ n = 1
    rw [← map_pow, ← map_pow]
    have hx : x ^ n = 1 := Subtype.ext x.property
    rw [hx, map_one, map_one]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp

theorem rootsHom_injective (ψ : Convention L p) (n : ℕ) (hn : 0 < n) :
    Function.Injective (rootsHom L p ψ n hn) := by
  intro x y h
  have h1 := character_injective L p ψ
    (congrArg (fun z : rootsOfUnity n ℂ => z.val) h)
  exact Subtype.ext (congrArg (fun z : CommGroup.torsion Lˣ => z.val) h1)

theorem rootsHom_surjective (ψ : Convention L p) (n : ℕ) (hn : 0 < n)
    (hnp : n.Coprime p) : Function.Surjective (rootsHom L p ψ n hn) := by
  intro z
  let c : primeToRoots p ℂˣ := ⟨z.val, ⟨n, hn, hnp, z.property⟩⟩
  let t := ψ.symm c
  have ht : t ^ n = 1 := by
    apply ψ.injective
    rw [map_pow, map_one]
    change (ψ (ψ.symm c)) ^ n = 1
    rw [ψ.apply_symm_apply]
    exact Subtype.ext z.property
  let x : rootsOfUnity n L := ⟨t.val, congrArg (fun u : CommGroup.torsion Lˣ => u.val) ht⟩
  refine ⟨x, Subtype.ext ?_⟩
  change (ψ (rootsToTorsion L n hn x)).val = z.val
  have hx : rootsToTorsion L n hn x = t := Subtype.ext rfl
  rw [hx]
  exact congrArg (fun u : primeToRoots p ℂˣ => u.val) (ψ.apply_symm_apply c)

def rootsEquiv (ψ : Convention L p) (n : ℕ) (hn : 0 < n) (hnp : n.Coprime p) :
    rootsOfUnity n L ≃* rootsOfUnity n ℂ :=
  MulEquiv.ofBijective (rootsHom L p ψ n hn)
    ⟨rootsHom_injective L p ψ n hn, rootsHom_surjective L p ψ n hn hnp⟩

@[simp] theorem rootsEquiv_val (ψ : Convention L p) (n : ℕ) (hn : 0 < n)
    (hnp : n.Coprime p) (x : rootsOfUnity n L) :
    (rootsEquiv L p ψ n hn hnp x).val = character L p ψ (rootsToTorsion L n hn x) := rfl

end Feit.PrimeToRootConventionR4
