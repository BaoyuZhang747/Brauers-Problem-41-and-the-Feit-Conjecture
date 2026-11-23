import Feit.ProjectiveIntertwiners
import Feit.BKNTOriginalCochainLiftR51

/-! The literal common-return equation compares two complex matrix
systems, with independently mapped root-valued factors. No automorphism
of the cyclotomic closure is extended to an automorphism of C. -/
noncomputable section
set_option Elab.async false
namespace Feit.BKNTOriginalReturnFactorR51
open ProjectiveCochains ProjectiveIntertwiners

variable {G K ι : Type*} [Monoid G] [Field K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem coboundary_of_two_systems
    (f g : G → G → Kˣ) (b : G → Kˣ)
    (P Q : G → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun x => (P x : Matrix ι ι K)))
    (hQ : HasMatrixFactor g (fun x => (Q x : Matrix ι ι K)))
    (hT : ∀ x, (T : Matrix ι ι K) * (Q x : Matrix ι ι K) =
      (b x : K) • (P x : Matrix ι ι K) * (T : Matrix ι ι K))
    (x y : G) : coboundary b x y = g x y / f x y := by
  have hm : ((g x y : K) * (b (x * y) : K)) •
      ((P (x * y) : Matrix ι ι K) * (T : Matrix ι ι K)) =
      ((b x : K) * (b y : K) * (f x y : K)) •
      ((P (x * y) : Matrix ι ι K) * (T : Matrix ι ι K)) := by
    calc
      _ = (T : Matrix ι ι K) *
          ((Q x : Matrix ι ι K) * (Q y : Matrix ι ι K)) := by
        rw [hQ x y, Matrix.mul_smul, hT (x * y)]
        simp only [Matrix.smul_mul, smul_smul]
      _ = ((b x : K) * (b y : K)) •
          (((P x : Matrix ι ι K) * (P y : Matrix ι ι K)) * (T : Matrix ι ι K)) := by
        rw [← Matrix.mul_assoc, hT x]
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
        rw [hT y]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = _ := by rw [hP x y, Matrix.smul_mul, smul_smul]
  have hs := scalar_eq_of_smul_unit_eq (P (x * y) * T) hm
  have hu : g x y * b (x * y) = b x * b y * f x y := by
    apply Units.ext
    simpa only [Units.val_mul] using hs
  apply (div_eq_iff_eq_mul).mpr
  change b x * b y = (g x y / f x y) * b (x * y)
  calc
    b x * b y = (b x * b y * f x y) / f x y := by simp
    _ = (g x y * b (x * y)) / f x y := by rw [hu]
    _ = _ := by simp [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc]

theorem quotient_coboundary_of_two_systems
    {J : Type*} [Monoid J] (π : G →* J) (hπ : Function.Surjective π)
    (f g : J → J → Kˣ) (b : J → Kˣ)
    (P Q : G → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor (fun x y => f (π x) (π y)) (fun x => (P x : Matrix ι ι K)))
    (hQ : HasMatrixFactor (fun x y => g (π x) (π y)) (fun x => (Q x : Matrix ι ι K)))
    (hT : ∀ x, (T : Matrix ι ι K) * (Q x : Matrix ι ι K) =
      (b (π x) : K) • (P x : Matrix ι ι K) * (T : Matrix ι ι K))
    (x y : J) : coboundary b x y = g x y / f x y := by
  obtain ⟨u, rfl⟩ := hπ x
  obtain ⟨v, rfl⟩ := hπ y
  simpa only [coboundary, map_mul] using
    coboundary_of_two_systems (fun a b => f (π a) (π b))
      (fun a b => g (π a) (π b)) (fun a => b (π a)) P Q T hP hQ hT u v

theorem exists_same_cyclotomic_return
    {J : Type*} [Group J] [Finite J] (π : G →* J) (hπ : Function.Surjective π)
    (f g : J → J → ℂˣ) (b : J → ℂˣ) (hb : b 1 = 1)
    (hf : ∀ x y, IsOfFinOrder (f x y)) (hg : ∀ x y, IsOfFinOrder (g x y))
    (P Q : G → (Matrix ι ι ℂ)ˣ) (T : (Matrix ι ι ℂ)ˣ)
    (hP : HasMatrixFactor (fun x y => f (π x) (π y)) (fun x => (P x : Matrix ι ι ℂ)))
    (hQ : HasMatrixFactor (fun x y => g (π x) (π y)) (fun x => (Q x : Matrix ι ι ℂ)))
    (hT : ∀ x, (T : Matrix ι ι ℂ) * (Q x : Matrix ι ι ℂ) =
      (b (π x) : ℂ) • (P x : Matrix ι ι ℂ) * (T : Matrix ι ι ℂ)) :
    ∃ v : J → cyclotomicClosureˣ, v 1 = 1 ∧
      ∀ q, Units.map cyclotomicClosure.subtype.toMonoidHom (v q) = b q := by
  apply BKNTOriginalCochainLiftR51.exists_same_cyclotomic_cochain b hb
  intro x y
  rw [quotient_coboundary_of_two_systems π hπ f g b P Q T hP hQ hT, div_eq_mul_inv]
  exact (hg x y).mul (hf x y).inv

#check coboundary_of_two_systems
#check quotient_coboundary_of_two_systems
#check exists_same_cyclotomic_return
end Feit.BKNTOriginalReturnFactorR51
