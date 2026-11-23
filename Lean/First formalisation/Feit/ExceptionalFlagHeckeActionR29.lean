import Feit.G2OriginalFlagOperatorsR28

/-! The original flag incidence action derives the full exceptional Hecke
action for any rank, including type F4. Only the generic permutation/kernel
lemmas of G2OriginalFlagOperatorsR28 are used. No group-type recognition,
splitting, constituent extension, or inertia conclusion is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.ExceptionalFlagHeckeActionR29
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalFlagOperatorsR28
open Feit.CoxeterHeckePresentationR2

variable {I V : Type*} [AddCommGroup V] [Module ℚ V]
  (M : CoxeterMatrix I) (q : I → ℚ)

theorem intertwines_of_generators
    (L R : CoxeterHeckePresentationR2.Algebra ℚ M q →ₐ[ℚ] Module.End ℚ V)
    (D : Module.End ℚ V)
    (hgen : ∀ i, D * L (generator ℚ M q i) = R (generator ℚ M q i) * D)
    (a : CoxeterHeckePresentationR2.Algebra ℚ M q) : D * L a = R a * D := by
  apply generator_induction ℚ M q (P := fun z => D * L z = R z * D)
  · intro c
    rw [L.commutes, R.commutes]
    exact (_root_.Algebra.commutes c D).symm
  · exact hgen
  · intro a b ha hb
    simp only [map_add, mul_add, add_mul, ha, hb]
  · intro a b ha hb
    simp only [map_mul]
    calc
      D * (L a * L b) = (D * L a) * L b := (mul_assoc _ _ _).symm
      _ = (R a * D) * L b := by rw [ha]
      _ = R a * (D * L b) := mul_assoc _ _ _
      _ = R a * (R b * D) := by rw [hb]
      _ = (R a * R b) * D := (mul_assoc _ _ _).symm

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (B : Subgroup (fixed sigma (2 * f)))
  (p : Equiv.Perm ((fixed sigma (2 * f)) ⧸ B))
  (K : I → Matrix ((fixed sigma (2 * f)) ⧸ B) ((fixed sigma (2 * f)) ⧸ B) ℚ)
  (H : CoxeterHeckePresentationR2.Algebra ℚ M q →ₐ[ℚ]
    Module.End ℚ (((fixed sigma (2 * f)) ⧸ B) → ℚ))
  (hgen : ∀ i, H (generator ℚ M q i) = Matrix.toLinAlgEquiv' (K i))

include hgen in
theorem normal_commutes
    (hK : ∀ (g : fixed sigma (2 * f)) i x y, K i x y = K i (g • x) (g • y))
    (g : fixed sigma (2 * f)) (a : CoxeterHeckePresentationR2.Algebra ℚ M q) :
    Commute (normalRepresentation sigma f B g) (H a) := by
  apply intertwines_of_generators M q H H (normalRepresentation sigma f B g)
  intro i
  rw [hgen]
  exact kernel_intertwining (normalAction sigma f B g) (K i) (K i) (hK g i)

variable (d : I → I)
  (theta : CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[ℚ]
    CoxeterHeckePresentationR2.Algebra ℚ M q)
  (htheta : ∀ i, theta (generator ℚ M q i) = generator ℚ M q (d i))
  (hK : ∀ i x y, K i x y = K (d i) (p x) (p y))

include hgen htheta hK in
theorem exceptional_intertwines (a : CoxeterHeckePresentationR2.Algebra ℚ M q) :
    (exceptionalUnit sigma f B p).val * H a =
      H (theta a) * (exceptionalUnit sigma f B p).val := by
  apply intertwines_of_generators M q H (H.comp theta.toAlgHom)
    (exceptionalUnit sigma f B p).val
  intro i
  change (exceptionalUnit sigma f B p).val * H (generator ℚ M q i) =
    H (theta (generator ℚ M q i)) * (exceptionalUnit sigma f B p).val
  rw [htheta, hgen, hgen]
  exact kernel_intertwining p (K i) (K (d i)) (hK i)

include htheta in
theorem diagram_involutive (hd : Function.Involutive d)
    (a : CoxeterHeckePresentationR2.Algebra ℚ M q) : theta (theta a) = a := by
  have heq : theta.toAlgHom.comp theta.toAlgHom = AlgHom.id ℚ _ := by
    apply hom_ext ℚ M q
    intro i
    change theta (theta (generator ℚ M q i)) = generator ℚ M q i
    rw [htheta, htheta, hd]
  exact DFunLike.congr_fun heq a

include hgen htheta hK in
theorem exceptional_square_commutes (hd : Function.Involutive d)
    (a : CoxeterHeckePresentationR2.Algebra ℚ M q) :
    Commute ((exceptionalUnit sigma f B p).val ^ 2) (H a) := by
  have h1 := exceptional_intertwines M q sigma f B p K H hgen d theta htheta hK a
  have h2 := exceptional_intertwines M q sigma f B p K H hgen d theta htheta hK (theta a)
  rw [diagram_involutive M q d theta htheta hd a] at h2
  change _ * H a = H a * _
  rw [pow_two]
  calc
    _ = (exceptionalUnit sigma f B p).val *
        ((exceptionalUnit sigma f B p).val * H a) := mul_assoc _ _ _
    _ = (exceptionalUnit sigma f B p).val *
        (H (theta a) * (exceptionalUnit sigma f B p).val) := by rw [h1]
    _ = ((exceptionalUnit sigma f B p).val * H (theta a)) *
        (exceptionalUnit sigma f B p).val := (mul_assoc _ _ _).symm
    _ = (H a * (exceptionalUnit sigma f B p).val) *
        (exceptionalUnit sigma f B p).val := by rw [h2]
    _ = _ := mul_assoc _ _ _

end Feit.ExceptionalFlagHeckeActionR29
