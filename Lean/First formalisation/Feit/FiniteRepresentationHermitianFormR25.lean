import Feit.FiniteFunctionHermitianAverageR25

/-! One explicit positive invariant Hermitian form for a finite representation.
The same form is preserved after composition with any homomorphism into the
original group; it is not reselected for a transported source. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteRepresentationHermitianFormR25
open FiniteFunctionHermitianAverageR25

variable {L : Type*} [Group L] [Fintype L] {d : ℕ}
  (rho : Representation ℂ L (Fin d → ℂ))

def form (v w : Fin d → ℂ) : ℂ := valuePair (fun l => rho l) v w

def energy (v : Fin d → ℂ) : ℝ :=
  ∑ l : L, ∑ i : Fin d, Complex.normSq (rho l v i)

theorem form_add_left (v₁ v₂ w : Fin d → ℂ) :
    form rho (v₁ + v₂) w = form rho v₁ w + form rho v₂ w := by
  simp only [form, valuePair, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem form_add_right (v w₁ w₂ : Fin d → ℂ) :
    form rho v (w₁ + w₂) = form rho v w₁ + form rho v w₂ := by
  simp only [form, valuePair, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem form_smul_left (c : ℂ) (v w : Fin d → ℂ) :
    form rho (c • v) w = starRingEnd ℂ c * form rho v w := by
  simp only [form, valuePair, map_smul, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_assoc, Finset.mul_sum]

theorem form_smul_right (c : ℂ) (v w : Fin d → ℂ) :
    form rho v (c • w) = c * form rho v w := by
  simp only [form, valuePair, map_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm, mul_assoc]

theorem form_conjugate (v w : Fin d → ℂ) :
    starRingEnd ℂ (form rho v w) = form rho w v := by
  simp only [form, valuePair, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

theorem form_diagonal (v : Fin d → ℂ) : form rho v v = (energy rho v : ℂ) := by
  unfold form valuePair energy
  simp only [← Complex.normSq_eq_conj_mul_self]
  change (∑ l : L, ∑ i : Fin d, Complex.ofRealHom (Complex.normSq (rho l v i))) =
    Complex.ofRealHom (∑ l : L, ∑ i : Fin d, Complex.normSq (rho l v i))
  simp only [map_sum]

theorem energy_nonneg (v : Fin d → ℂ) : 0 ≤ energy rho v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_pos (v : Fin d → ℂ) (hv : v ≠ 0) : 0 < energy rho v := by
  unfold energy
  apply Finset.sum_pos' (fun l _ => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))
  refine ⟨1, Finset.mem_univ _, ?_⟩
  simp only [map_one, Module.End.one_apply]
  have hex : ∃ i : Fin d, v i ≠ 0 := by
    by_contra! hh
    apply hv
    funext i
    exact hh i
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem form_invariant (a : L) (v w : Fin d → ℂ) :
    form rho (rho a v) (rho a w) = form rho v w := by
  unfold form valuePair
  apply Fintype.sum_equiv (Equiv.mulRight a)
  intro l
  simp only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply]

theorem form_comp_invariant {H : Type*} [Monoid H] (f : H →* L)
    (a : H) (v w : Fin d → ℂ) :
    form rho ((rho.comp f) a v) ((rho.comp f) a w) = form rho v w :=
  form_invariant rho (f a) v w

end Feit.FiniteRepresentationHermitianFormR25
