import Feit.B3LinearOriginalKappaR50
import Feit.B3LinearOriginalTorusCorrectionsR50

/-! Apply the SAME primitive torus/representative dictionary and inducing
character definition to the original Borel. The three response values and
positive-field/diagonal line invariance are derived; no operator response is
an input. Standard coordinate and Frobenius laws remain explicit source data. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalLineSourceR50
open B3LinearOriginalKappaR50 B3LinearOriginalTorusCorrectionsR50
variable {H B : Type*} [CommGroup H] [Group B]
  (g : H) (hg : ∀ x : H, ∃ n : ℕ, g^n=x)
  (kappa : H →* ℂˣ) (hkg : (kappa g : ℂ)=Complex.I)
  (coord : B →* (Fin 3 → H)) (beta : B →* ℂˣ)
  (hbeta : ∀ x, beta x=kappa (∏ i,coord x i))

include hg hkg hbeta in
theorem original_correction_values
    (a : Fin 3 → H) (ha : ¬IsSquare (∏ i,a i))
    (w : Fin 3 → Equiv.Perm (Fin 3)) (b : Bool → Fin 3 → B)
    (hb : ∀ e k, coord (b e k)=if e=true then
      (if k=2 then inversePermutationCorrection (w k) a else permutationCorrection (w k) a)
      else 1) :
    ∀ e k, (beta (b e k)⁻¹ : ℂ)=if e=true ∧ k=2 then -1 else 1 := by
  intro e k
  have hi : (∏ i, coord ((b e k)⁻¹) i)=(∏ i,coord (b e k) i)⁻¹ := by
    rw [map_inv]
    exact Finset.prod_inv_distrib _
  rw [hbeta,hi]
  cases e with
  | false => simp [hb]
  | true =>
    by_cases hk : k=2
    · simp only [hb,ite_true,hk,inverse_permutation_product,inv_inv,
        and_self,ite_true]
      exact original_nonsquare_kappa_square g hg kappa hkg (∏ i,a i) ha
    · simp [hb,hk,permutation_product]

include hbeta in
theorem original_diagonal_line (delta : MulAut B)
    (hcoord : ∀ x, coord (delta x)=coord x) (x : B) : beta (delta x)=beta x := by
  rw [hbeta,hbeta,hcoord]

include hg hkg hbeta in
theorem original_positive_field_line (phi : MulAut B)
    (p : ℕ) (hp : Odd p) (hsquare : ∀ x : B, IsSquare (∏ i,coord x i))
    (hcoord : ∀ x i, coord (phi x) i=(coord x i)^p) (x : B) :
    beta (phi x)=beta x := by
  rw [hbeta,hbeta]
  have hc : (∏ i,coord (phi x) i)=(∏ i,coord x i)^p := by
    simp only [hcoord,Finset.prod_pow]
  rw [hc]
  exact original_square_kappa_odd_power g hg kappa hkg (∏ i,coord x i) (hsquare x) p hp

set_option pp.maxSteps 20000 in
#check original_correction_values
set_option pp.maxSteps 20000 in
#check original_diagonal_line
set_option pp.maxSteps 20000 in
#check original_positive_field_line
end Feit.B3LinearOriginalLineSourceR50
