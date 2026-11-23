import Feit.G2PrincipalScalarExtensionR28
import Feit.G2OriginalFixedSixR28
import Feit.MatrixPermutationConjugationR3

/-! Literal flags of the same fixed-point group. Geometric incidence invariance
and the exceptional root/parabolic interchange imply the required operator
identities. The original Borel, Hecke normalization and character dictionary
remain precise cited background attachments; no desired extension is input. -/
noncomputable section
open scoped Classical
namespace Feit.G2OriginalFlagOperatorsR28
open Feit.EndomorphismFixedPeriodR11 Feit.MatrixPermutationConjugationR3
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26

variable {Ω : Type*} [Fintype Ω]

def permutationUnits : Equiv.Perm Ω →* (Module.End ℚ (Ω → ℚ))ˣ :=
  (Units.map Matrix.toLinAlgEquiv'.toMonoidHom).comp
    (Matrix.permMatrixHom (R := ℚ) (n := Ω)).toHomUnits

theorem kernel_conjugation (p : Equiv.Perm Ω) (A D : Matrix Ω Ω ℚ)
    (h : ∀ x y, A x y = D (p x) (p y)) :
    (permutationUnits p).val * Matrix.toLinAlgEquiv' A * (permutationUnits p).inv =
      Matrix.toLinAlgEquiv' D := by
  have he : Matrix.reindex p p A = D := by
    ext x y
    change A (p.symm x) (p.symm y) = D x y
    simpa only [Equiv.apply_symm_apply] using h (p.symm x) (p.symm y)
  rw [reindex_eq_conjugation] at he
  simpa [permutationUnits, permutationUnit] using congrArg (Matrix.toLinAlgEquiv' (R := ℚ)) he

theorem kernel_intertwining (p : Equiv.Perm Ω) (A D : Matrix Ω Ω ℚ)
    (h : ∀ x y, A x y = D (p x) (p y)) :
    (permutationUnits p).val * Matrix.toLinAlgEquiv' A =
      Matrix.toLinAlgEquiv' D * (permutationUnits p).val := by
  calc
    _ = ((permutationUnits p).val * Matrix.toLinAlgEquiv' A *
        (permutationUnits p).inv) * (permutationUnits p).val := by
      simp only [mul_assoc, Units.inv_val, mul_one]
    _ = _ := by rw [kernel_conjugation p A D h]

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
variable [Fintype (fixed sigma (2 * f))] (B : Subgroup (fixed sigma (2 * f)))
local notation "Flags" => S ⧸ B

def normalAction : S →* Equiv.Perm Flags := MulAction.toPermHom S Flags

def normalRepresentation : Representation ℚ S (Flags → ℚ) :=
  (Units.coeHom _).comp (permutationUnits.comp (normalAction sigma f B))

variable (p : Equiv.Perm ((fixed sigma (2 * f)) ⧸ B))
  (hp : ∀ g : fixed sigma (2 * f), p (QuotientGroup.mk g) =
    QuotientGroup.mk (automorphism sigma (2 * f) hr g))

include hp in
theorem flag_covariance (g : S) (x : Flags) :
    p (g • x) = phi g • p x := by
  refine Quotient.inductionOn x ?_
  intro h
  change p (QuotientGroup.mk (g * h)) = phi g • p (QuotientGroup.mk h)
  rw [hp, hp]
  change QuotientGroup.mk (phi (g * h)) = QuotientGroup.mk (phi g * phi h)
  rw [map_mul]

include hp in
theorem flag_power_mk (n : ℕ) (g : S) :
    (p ^ n) (QuotientGroup.mk g) = QuotientGroup.mk ((phi ^ n) g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change p ((p ^ n) (QuotientGroup.mk g)) = QuotientGroup.mk (phi ((phi ^ n) g))
    rw [ih, hp]

include hp in
theorem flag_period : p ^ (2 * f) = 1 := by
  ext x
  refine Quotient.inductionOn x ?_
  intro g
  rw [flag_power_mk sigma f hr B p hp, automorphism_power]
  rfl

include hp in
theorem flag_conjugation (g : S) :
    p * normalAction sigma f B g * p⁻¹ = normalAction sigma f B (phi g) := by
  ext x
  change p (g • p.symm x) = phi g • x
  rw [flag_covariance sigma f hr B p hp, Equiv.apply_symm_apply]

def exceptionalUnit : (Module.End ℚ (Flags → ℚ))ˣ := permutationUnits p

include hp in
theorem exceptional_period : exceptionalUnit sigma f B p ^ (2 * f) = 1 := by
  change permutationUnits p ^ (2 * f) = 1
  rw [← map_pow, flag_period sigma f hr B p hp, map_one]

include hp in
theorem exceptional_normal_conjugation (g : S) :
    (exceptionalUnit sigma f B p).val * normalRepresentation sigma f B g *
      (exceptionalUnit sigma f B p).inv = normalRepresentation sigma f B (phi g) := by
  have he := congrArg (fun a => (permutationUnits a).val)
    (flag_conjugation sigma f hr B p hp g)
  simpa [exceptionalUnit, normalRepresentation, permutationUnits, permutationUnit] using he

variable (K : Fin 2 → Matrix ((fixed sigma (2 * f)) ⧸ B) ((fixed sigma (2 * f)) ⧸ B) ℚ)
  (hK : ∀ (g : fixed sigma (2 * f)) (i : Fin 2)
    (x y : (fixed sigma (2 * f)) ⧸ B), K i x y = K i (g • x) (g • y))
  (hSwap : ∀ (i : Fin 2) (x y : (fixed sigma (2 * f)) ⧸ B),
    K i x y = K i.rev (p x) (p y))
  (rho : Hecke ((3 : ℚ) ^ f) →ₐ[ℚ] Module.End ℚ (((fixed sigma (2 * f)) ⧸ B) → ℚ))
  (hgen : ∀ i : Fin 2, rho (gen ((3 : ℚ) ^ f) i) = Matrix.toLinAlgEquiv' (K i))

include hK hgen in
theorem normal_hecke_commutation (g : S) (i : Fin 2) :
    Commute (normalRepresentation sigma f B g) (rho (gen ((3 : ℚ) ^ f) i)) := by
  change (normalRepresentation sigma f B g) * rho (gen ((3 : ℚ) ^ f) i) =
    rho (gen ((3 : ℚ) ^ f) i) * (normalRepresentation sigma f B g)
  rw [hgen]
  exact kernel_intertwining (normalAction sigma f B g) (K i) (K i) (hK g i)

include hSwap hgen in
theorem exceptional_generator_swap (i : Fin 2) :
    (exceptionalUnit sigma f B p).val * rho (gen ((3 : ℚ) ^ f) i) =
      rho (gen ((3 : ℚ) ^ f) i.rev) * (exceptionalUnit sigma f B p).val := by
  rw [hgen, hgen]
  exact kernel_intertwining p (K i) (K i.rev) (hSwap i)

end Feit.G2OriginalFlagOperatorsR28
