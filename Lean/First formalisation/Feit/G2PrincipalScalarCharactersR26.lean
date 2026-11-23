import Feit.G2PrincipalHeckeSwapR26

/-! Four literal rational scalar characters of the canonical G2 Hecke algebra.
Their exact swap action is derived. No exhaustion of all simple modules or
identification with original principal-series character labels is asserted. -/
noncomputable section
namespace Feit.G2PrincipalScalarCharactersR26
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26

def signValue (q : ℚ) : Bool → ℚ
  | false => -1
  | true => q

def scalarImages (q : ℚ) (a b : Bool) : Fin 2 → ℚ :=
  ![signValue q a, signValue q b]

theorem scalarImages_quadratic (q : ℚ) (a b : Bool) (i : Fin 2) :
    (scalarImages q a b i - algebraMap ℚ ℚ q) * (scalarImages q a b i + 1) = 0 := by
  fin_cases i <;> cases a <;> cases b <;> simp [scalarImages, signValue]

theorem scalarImages_braid (q : ℚ) (a b : Bool) (i j : Fin 2) :
    CoxeterHeckePresentationR2.word (scalarImages q a b)
        (CoxeterSystem.braidWord CoxeterMatrix.G₂ i j) =
      CoxeterHeckePresentationR2.word (scalarImages q a b)
        (CoxeterSystem.braidWord CoxeterMatrix.G₂ j i) := by
  fin_cases i <;> fin_cases j
  · rfl
  · simp [CoxeterMatrix.G₂, CoxeterSystem.braidWord, CoxeterSystem.alternatingWord,
      CoxeterHeckePresentationR2.word, scalarImages, mul_comm, mul_left_comm, mul_assoc]
  · simp [CoxeterMatrix.G₂, CoxeterSystem.braidWord, CoxeterSystem.alternatingWord,
      CoxeterHeckePresentationR2.word, scalarImages, mul_comm, mul_left_comm, mul_assoc]
  · rfl

def character (q : ℚ) (a b : Bool) : Hecke q →ₐ[ℚ] ℚ :=
  CoxeterHeckePresentationR2.evaluate ℚ CoxeterMatrix.G₂ (fun _ => q)
    (scalarImages q a b) (scalarImages_quadratic q a b) (scalarImages_braid q a b)

theorem character_generator (q : ℚ) (a b : Bool) (i : Fin 2) :
    character q a b (gen q i) = scalarImages q a b i :=
  CoxeterHeckePresentationR2.evaluate_generator ℚ CoxeterMatrix.G₂ (fun _ => q)
    (scalarImages q a b) (scalarImages_quadratic q a b) (scalarImages_braid q a b) i

theorem character_zero (q : ℚ) (a b : Bool) :
    character q a b (gen q 0) = signValue q a := by
  rw [character_generator]
  rfl

theorem character_one (q : ℚ) (a b : Bool) :
    character q a b (gen q 1) = signValue q b := by
  rw [character_generator]
  rfl

theorem signValue_injective (q : ℚ) (hq : 1 < q) : Function.Injective (signValue q) := by
  have hne : q ≠ -1 := by linarith
  intro a b h
  cases a <;> cases b <;> simp_all [signValue]

theorem character_injective (q : ℚ) (hq : 1 < q) :
    Function.Injective (fun p : Bool × Bool => character q p.1 p.2) := by
  intro p r h
  have h0 := congrArg (fun F : Hecke q →ₐ[ℚ] ℚ => F (gen q 0)) h
  have h1 := congrArg (fun F : Hecke q →ₐ[ℚ] ℚ => F (gen q 1)) h
  rw [character_zero, character_zero] at h0
  rw [character_one, character_one] at h1
  exact Prod.ext (signValue_injective q hq h0) (signValue_injective q hq h1)

theorem character_swap (q : ℚ) (a b : Bool) :
    (character q a b).comp (swap q).toAlgHom = character q b a := by
  apply CoxeterHeckePresentationR2.hom_ext ℚ CoxeterMatrix.G₂ (fun _ => q)
  intro i
  change character q a b (swap q (gen q i)) = character q b a (gen q i)
  rw [swap_generator, character_generator, character_generator]
  fin_cases i <;> rfl

theorem character_swap_fixed_iff (q : ℚ) (hq : 1 < q) (a b : Bool) :
    (character q a b).comp (swap q).toAlgHom = character q a b ↔ a = b := by
  rw [character_swap]
  constructor
  · intro h
    have hp : (b, a) = (a, b) := character_injective q hq h
    exact (congrArg Prod.fst hp).symm
  · intro h
    subst b
    rfl

theorem character_swap_not_fixed (q : ℚ) (hq : 1 < q) (a b : Bool) (hab : a ≠ b) :
    (character q a b).comp (swap q).toAlgHom ≠ character q a b := by
  intro h
  exact hab ((character_swap_fixed_iff q hq a b).mp h)

end Feit.G2PrincipalScalarCharactersR26
