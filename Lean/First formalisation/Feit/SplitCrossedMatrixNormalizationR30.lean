import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Ring.Commute

/-! The central-element argument in the stable crossed Hecke block. This
intermediate lemma starts with an inner implementer, not with a normalized
involution. A nonzero split matrix quotient forces its normalization. -/
noncomputable section
namespace Feit.SplitCrossedMatrixNormalizationR30

variable {K n m B : Type*} [Field K]
  [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m] [Nonempty m]
  [Ring B] [Algebra K B]

theorem exists_normalized_of_inner
    (theta : Matrix n n K ≃ₐ[K] Matrix n n K)
    (eta : Matrix n n K →ₐ[K] B) (j : Bˣ) (hj : j ^ 2 = 1)
    (hcross : ∀ x, (j : B) * eta x * j.inv = eta (theta x))
    (hspan : ∀ b : B, ∃ x y, b = eta x + eta y * (j : B))
    (pi : B →ₐ[K] Matrix m m K) (hpi : Function.Surjective pi)
    (J0 : (Matrix n n K)ˣ)
    (hinner : ∀ x, theta x = (J0 : Matrix n n K) * x * J0.inv) :
    ∃ J : (Matrix n n K)ˣ, J ^ 2 = 1 ∧
      (∀ x, theta x = (J : Matrix n n K) * x * J.inv) ∧
      theta (J : Matrix n n K) = J := by
  let z : B := eta (J0.inv) * (j : B)
  have hmove (x : Matrix n n K) : (j : B) * eta x = eta (theta x) * j := by
    have h := congrArg (fun b : B => b * (j : B)) (hcross x)
    simpa only [mul_assoc, Units.inv_val, mul_one] using h
  have hfix : theta (J0 : Matrix n n K) = J0 := by
    rw [hinner]
    simp only [mul_assoc, Units.val_inv, mul_one]
  have hjJ : Commute (j : B) (eta (J0 : Matrix n n K)) := by
    change (j : B) * eta (J0 : Matrix n n K) = eta (J0 : Matrix n n K) * j
    simpa only [hfix] using hmove (J0 : Matrix n n K)
  have hjInv : Commute (j : B) (eta (J0.inv)) := by
    let U : Bˣ := Units.map eta.toMonoidHom J0
    have hU : Commute (j : B) (U : B) := hjJ
    simpa only [U, Units.coe_map_inv] using! hU.units_inv_right
  have hzj : Commute z (j : B) := by
    exact hjInv.symm.mul_left (Commute.refl (j : B))
  have hzx (x : Matrix n n K) : Commute z (eta x) := by
    change (eta (J0.inv) * (j : B)) * eta x = eta x * (eta (J0.inv) * j)
    calc
      (eta (J0.inv) * (j : B)) * eta x = eta (J0.inv) * ((j : B) * eta x) :=
        mul_assoc _ _ _
      _ = eta (J0.inv) * (eta (theta x) * j) := by rw [hmove]
      _ = (eta (J0.inv) * eta (theta x)) * j := (mul_assoc _ _ _).symm
      _ = (eta x * eta (J0.inv)) * j := by
        congr 1
        rw [← map_mul, ← map_mul, hinner]
        congr 1
        simp only [← mul_assoc, Units.inv_val, one_mul]
      _ = eta x * (eta (J0.inv) * j) := mul_assoc _ _ _
  have hz (b : B) : Commute z b := by
    obtain ⟨x, y, rfl⟩ := hspan b
    exact (hzx x).add_right ((hzx y).mul_right hzj)
  have hcenter : pi z ∈ Set.center (Matrix m m K) := by
    rw [Semigroup.mem_center_iff]
    intro M
    obtain ⟨b, rfl⟩ := hpi M
    simpa only [map_mul] using congrArg pi (hz b).eq.symm
  obtain ⟨u, hu0⟩ := (Matrix.center_eq_range (n := m) K) ▸ hcenter
  have hu : pi z = algebraMap K (Matrix m m K) u := hu0.symm
  have hUz : eta (J0 : Matrix n n K) * z = j := by
    change eta (J0 : Matrix n n K) * (eta (J0.inv) * (j : B)) = j
    rw [← mul_assoc, ← map_mul, Units.val_inv, map_one, one_mul]
  have hpj : pi (j : B) = u • pi (eta (J0 : Matrix n n K)) := by
    rw [← hUz, map_mul, hu, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  let A : Matrix n n K := u • (J0 : Matrix n n K)
  let f : Matrix n n K →ₐ[K] Matrix m m K := pi.comp eta
  have hfA : f A = pi (j : B) := by
    change pi (eta (u • (J0 : Matrix n n K))) = pi (j : B)
    rw [map_smul, map_smul, hpj]
  have hA : A ^ 2 = 1 := by
    apply f.toRingHom.injective
    change f (A ^ 2) = f 1
    rw [map_pow, map_one, hfA, ← map_pow]
    have hjv : (j : B) ^ 2 = 1 := by
      exact congrArg (fun v : Bˣ => (v : B)) hj
    rw [hjv, map_one]
  let J : (Matrix n n K)ˣ := Units.ofPowEqOne A 2 hA (by decide)
  have hJval : (J : Matrix n n K) = A := rfl
  have hintertwine (x : Matrix n n K) : A * x = theta x * A := by
    dsimp [A]
    rw [smul_mul_assoc, mul_smul_comm, hinner]
    simp only [mul_assoc, Units.inv_val, mul_one]
  refine ⟨J, Units.pow_ofPowEqOne hA (by decide), ?_, ?_⟩
  · intro x
    have h := congrArg (fun M : Matrix n n K => M * J.inv) (hintertwine x)
    rw [← hJval] at h
    simpa only [mul_assoc, Units.val_inv, mul_one] using h.symm
  · rw [hJval]
    change theta (u • (J0 : Matrix n n K)) = u • (J0 : Matrix n n K)
    rw [map_smul, hfix]

end Feit.SplitCrossedMatrixNormalizationR30
