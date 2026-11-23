import Feit.CarterReducedRawValueR25

/-! First-conjugate finite sum pairings and adjunction for the actual subgroup
averages. The coefficient maps are explicit; no positive form, unitary source,
or adjoint identity is supplied. Positivity and induced coset normalization are
separate consumers of this finite-sum calculation. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteFunctionHermitianAverageR25
open RadicalSemilinearReturnR13 RadicalAverageProductCompositionR14
open RadicalAverageTranslationR14 RadicalThetaReductionR14

variable {G S V : Type*} [Group G] [Fintype G] [Fintype S]
  [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (A : S → V →ₗ[ℂ] (Fin d → ℂ))

def valuePair (v w : V) : ℂ :=
  ∑ s : S, ∑ i : Fin d, starRingEnd ℂ (A s v i) * A s w i

def finitePair (f g : G → V) : ℂ := ∑ x : G, valuePair A (f x) (g x)

theorem finitePair_add_left (f₁ f₂ g : G → V) :
    finitePair A (f₁ + f₂) g = finitePair A f₁ g + finitePair A f₂ g := by
  simp only [finitePair, valuePair, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

theorem finitePair_add_right (f g₁ g₂ : G → V) :
    finitePair A f (g₁ + g₂) = finitePair A f g₁ + finitePair A f g₂ := by
  simp only [finitePair, valuePair, Pi.add_apply, map_add, mul_add,
    Finset.sum_add_distrib]

theorem finitePair_smul_left (c : ℂ) (f g : G → V) :
    finitePair A (c • f) g = starRingEnd ℂ c * finitePair A f g := by
  simp only [finitePair, valuePair, Pi.smul_apply, map_smul, smul_eq_mul,
    map_mul, mul_assoc, Finset.mul_sum]

theorem finitePair_smul_right (c : ℂ) (f g : G → V) :
    finitePair A f (c • g) = c * finitePair A f g := by
  simp only [finitePair, valuePair, Pi.smul_apply, map_smul, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finitePair_sum_left {ι : Type*} (t : Finset ι)
    (f : ι → G → V) (g : G → V) :
    finitePair A (∑ i ∈ t, f i) g = ∑ i ∈ t, finitePair A (f i) g := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [finitePair, valuePair]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, finitePair_add_left, ih, Finset.sum_insert hi]

theorem finitePair_sum_right {ι : Type*} (t : Finset ι)
    (f : G → V) (g : ι → G → V) :
    finitePair A f (∑ i ∈ t, g i) = ∑ i ∈ t, finitePair A f (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [finitePair, valuePair]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, finitePair_add_right, ih, Finset.sum_insert hi]

theorem translate_adjoint (m : G) (f g : G → V) :
    finitePair A (translate (K := ℂ) m f) g =
      finitePair A f (translate (K := ℂ) m⁻¹ g) := by
  unfold finitePair
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft m)
  intro x
  simp only [translate_apply, inv_inv, Equiv.coe_mulLeft, inv_mul_cancel_left]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem radical_eq_sum_translate (H : Subgroup G) (f : G → V) :
    radical (K := ℂ) H f = ∑ u : H, translate (K := ℂ) (u : G) f := by
  funext x
  simp only [radical, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    translate_apply]

theorem average_adjoint (H : Subgroup G) (f g : G → V) :
    finitePair A (average (K := ℂ) H f) g =
      finitePair A f (average (K := ℂ) H g) := by
  unfold average
  simp only [LinearMap.smul_apply, finitePair_smul_left, finitePair_smul_right,
    map_inv₀, map_natCast]
  congr 1
  rw [radical_eq_sum_translate, finitePair_sum_left,
    radical_eq_sum_translate, finitePair_sum_right]
  calc
    _ = ∑ u : H, finitePair A f (translate (K := ℂ) ((u : G)⁻¹) g) := by
      apply Finset.sum_congr rfl
      intro u _
      exact translate_adjoint A (u : G) f g
    _ = ∑ u : H, finitePair A f (translate (K := ℂ) (u : G) g) := by
      apply Fintype.sum_equiv (Equiv.inv H)
      intro u
      rfl

theorem theta_adjoint_of_invariant (H : Subgroup G) (m : G) (f g : G → V)
    (hf : ∀ u : H, ∀ x, f ((u : G) * x) = f x)
    (hg : ∀ u : H, ∀ x, g ((u : G) * x) = g x) :
    finitePair A (theta (K := ℂ) H m f) g =
      finitePair A f (theta (K := ℂ) H m⁻¹ g) := by
  have hc : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hff := average_fixed (K := ℂ) H f hf hc
  have hgg := average_fixed (K := ℂ) H g hg hc
  change finitePair A (average (K := ℂ) H (translate m f)) g =
    finitePair A f (average (K := ℂ) H (translate m⁻¹ g))
  rw [average_adjoint, hgg, translate_adjoint, ← average_adjoint, hff]

end Feit.FiniteFunctionHermitianAverageR25
