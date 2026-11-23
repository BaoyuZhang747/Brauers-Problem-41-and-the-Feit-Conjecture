import Feit.EvenDTrialityA2DegreeR43
import Feit.IrrGaloisActions

/-! The original A2 triality branch uses the three degrees to retain the
same individual characters under every full actor. The exact three-label
series and its covariance are the published/source inputs; invariance of
the individual characters is proved here. The common nonzero degree scale
also handles the upper Lusztig-induced characters. No faithfulness of the
actor action is required, so its possible kernel is retained. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityA2InvarianceR44

inductive Label
  | trivial | middle | steinberg
  deriving DecidableEq

instance : Fintype Label where
  elems := {.trivial, .middle, .steinberg}
  complete l := by cases l <;> simp

def degree (q delta : ℤ) : Label → ℤ
  | .trivial => 1
  | .middle => q * (q + delta)
  | .steinberg => q^3

/-- Both split and unitary A2 degrees are distinct, including q=2. -/
theorem degree_injective (q delta : ℤ) (hq : 2 ≤ q)
    (hdelta : delta = 1 ∨ delta = -1) : Function.Injective (degree q delta) := by
  have hq0 : 0 < q := by omega
  have hlow : 1 < q * (q + delta) := by
    rcases hdelta with rfl | rfl <;> nlinarith
  have hhigh : q * (q + delta) < q^3 := by
    rcases hdelta with rfl | rfl
    · have hp : 0 < q^2 - q - 1 := by nlinarith
      nlinarith [mul_pos hq0 hp]
    · have hp : 0 < q^2 - q + 1 := by nlinarith
      nlinarith [mul_pos hq0 hp]
  intro l m h
  cases l <;> cases m <;> simp only [degree] at h ⊢ <;> first | rfl | omega

variable {G : Type} [Group G] [Finite G]

/-- A nonzero common scale preserves the original three-label distinction.
The scale may be a rational prime-to-p index; integrality is not assumed. -/
theorem character_degree_injective (q delta : ℤ) (hq : 2 ≤ q)
    (hdelta : delta = 1 ∨ delta = -1) (chi : Label → Irr G)
    (c : ℚ) (hc : c ≠ 0)
    (hdegree : ∀ l, ((chi l).degree : ℚ) = c * (degree q delta l : ℚ)) :
    Function.Injective (fun l => (chi l).degree) := by
  intro l m h
  change (chi l).degree = (chi m).degree at h
  have he : c * (degree q delta l : ℚ) = c * (degree q delta m : ℚ) := by
    rw [← hdegree, ← hdegree, h]
  have he' := mul_left_cancel₀ hc he
  exact degree_injective q delta hq hdelta (by exact_mod_cast he')

/-- Covariance of the actual three-character series and degree preservation
force equality of each character, for the SAME original automorphism. -/
theorem domain_fixed (q delta : ℤ) (hq : 2 ≤ q)
    (hdelta : delta = 1 ∨ delta = -1) (chi : Label → Irr G)
    (c : ℚ) (hc : c ≠ 0)
    (hdegree : ∀ l, ((chi l).degree : ℚ) = c * (degree q delta l : ℚ))
    (e : MulAut G)
    (hseries : ∀ l, Irr.domainConjugate e (chi l) ∈ Set.range chi)
    (l : Label) : Irr.domainConjugate e (chi l) = chi l := by
  obtain ⟨m, hm⟩ := hseries l
  have hv := congrArg (fun rho : Irr G => rho 1) hm
  simp only [Irr.domainConjugate_apply, map_one, Irr.apply_one] at hv
  have hd : (chi m).degree = (chi l).degree := by exact_mod_cast hv
  have hml := character_degree_injective q delta hq hdelta chi c hc hdegree hd
  simpa only [hml] using hm.symm

/-- Every element of the full actor group fixes the same selected label.
An action kernel is allowed and never quotiented away. -/
theorem full_actor_invariant {E : Type} [Group E]
    (q delta : ℤ) (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
    (chi : Label → Irr G) (c : ℚ) (hc : c ≠ 0)
    (hdegree : ∀ l, ((chi l).degree : ℚ) = c * (degree q delta l : ℚ))
    (action : E →* MulAut G)
    (hseries : ∀ e l, Irr.domainConjugate (action e) (chi l) ∈ Set.range chi)
    (e : E) (l : Label) (g : G) : chi l (action e g) = chi l g := by
  have h := domain_fixed q delta hq hdelta chi c hc hdegree (action e) (hseries e) l
  simpa only [Irr.domainConjugate_apply] using congrArg (fun rho : Irr G => rho g) h

end Feit.EvenDTrialityA2InvarianceR44
