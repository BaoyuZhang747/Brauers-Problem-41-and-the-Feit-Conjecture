import Feit.TypeA4ComponentSquareR13

/-! Normalize the same component image of the actual A4 longest word.
The nonzero scalar square root is an explicit intermediate witness; its
existence is discharged by the separate rational-square argument. -/
noncomputable section
namespace Feit.TypeA4NormalizedComponentR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable (q : K) (rho : TypeA K 5 q →ₐ[K] Matrix I I K) (s : K)

def normalized : Matrix I I K := s⁻¹ • rho (delta q)

theorem normalized_sq (hs : s ≠ 0)
    (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1) :
    normalized q rho s ^ 2 = 1 := by
  rw [normalized, smul_pow, hsquare, smul_smul, ← mul_pow,
    inv_mul_cancel₀ hs, one_pow, one_smul]

theorem normalized_mul_simple (i : Fin 4) :
    normalized q rho s * rho (simple q i) =
      rho (simple q i.rev) * normalized q rho s := by
  change (s⁻¹ • rho (delta q)) * rho (simple q i) =
    rho (simple q i.rev) * (s⁻¹ • rho (delta q))
  rw [smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul, delta_mul_simple]

theorem normalized_conjugates_simple (hs : s ≠ 0)
    (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1) (i : Fin 4) :
    normalized q rho s * rho (simple q i) * normalized q rho s =
      rho (simple q i.rev) := by
  rw [normalized_mul_simple, mul_assoc, ← pow_two, normalized_sq q rho s hs hsquare,
    mul_one]

theorem normalized_fixed (sigma : Matrix I I K →ₐ[K] Matrix I I K)
    (h : ∀ i, sigma (rho (simple q i)) = rho (simple q i)) :
    sigma (normalized q rho s) = normalized q rho s :=
  TypeA4ComponentSquareR13.scaled_delta_fixed q s⁻¹ rho sigma h

def normalizedUnit (hs : s ≠ 0)
    (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1) : (Matrix I I K)ˣ where
  val := normalized q rho s
  inv := normalized q rho s
  val_inv := by simpa only [pow_two] using normalized_sq q rho s hs hsquare
  inv_val := by simpa only [pow_two] using normalized_sq q rho s hs hsquare

theorem normalizedUnit_sq (hs : s ≠ 0)
    (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1) :
    normalizedUnit q rho s hs hsquare ^ 2 = 1 := by
  apply Units.ext
  change normalized q rho s ^ 2 = 1
  exact normalized_sq q rho s hs hsquare

theorem normalizedUnit_conjugates_simple (hs : s ≠ 0)
    (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1) (i : Fin 4) :
    (normalizedUnit q rho s hs hsquare).val * rho (simple q i) *
      ((normalizedUnit q rho s hs hsquare)⁻¹).val = rho (simple q i.rev) :=
  normalized_conjugates_simple q rho s hs hsquare i

theorem conjugates_of_generator_action (hs : s ≠ 0)
    (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1)
    (sigma : Matrix I I K →ₐ[K] Matrix I I K)
    (h : ∀ i, sigma (rho (simple q i)) = rho (simple q i.rev))
    (x : TypeA K 5 q) :
    normalized q rho s * rho x * normalized q rho s = sigma (rho x) := by
  have hc : normalized q rho s * rho x = sigma (rho x) * normalized q rho s := by
    refine generator_induction K (CoxeterMatrix.A 4) (fun _ => q)
      (P := fun y => normalized q rho s * rho y = sigma (rho y) * normalized q rho s)
      ?_ ?_ ?_ ?_ x
    · intro r
      simp only [AlgHom.commutes]
      exact (_root_.Algebra.commutes r (normalized q rho s)).symm
    · intro i
      rw [show generator K (CoxeterMatrix.A 4) (fun _ => q) i = simple q i from rfl, h]
      exact normalized_mul_simple q rho s i
    · intro a b ha hb
      rw [map_add, map_add, mul_add, add_mul, ha, hb]
    · intro a b ha hb
      rw [map_mul, map_mul]
      calc
        normalized q rho s * (rho a * rho b) =
            (normalized q rho s * rho a) * rho b := (mul_assoc _ _ _).symm
        _ = (sigma (rho a) * normalized q rho s) * rho b := by rw [ha]
        _ = sigma (rho a) * (normalized q rho s * rho b) := mul_assoc _ _ _
        _ = sigma (rho a) * (sigma (rho b) * normalized q rho s) := by rw [hb]
        _ = (sigma (rho a) * sigma (rho b)) * normalized q rho s := (mul_assoc _ _ _).symm
  rw [hc, mul_assoc, ← pow_two, normalized_sq q rho s hs hsquare, mul_one]

end Feit.TypeA4NormalizedComponentR14
