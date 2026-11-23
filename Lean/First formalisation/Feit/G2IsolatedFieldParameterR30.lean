import Feit.G2IsolatedRationalInversionR30
import Mathlib.Tactic.Group

/-! The original ordinary-Frobenius parameter transport. The pinned split-torus
power action gives an explicit geometric transporter; centralizer Lang then
constructs its rational form. No parameter conjugacy or character invariance
is an external premise. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2IsolatedFieldParameterR30
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {D : Type*} [Group D]

def fieldParameter (F psi : MulAut D) (hcomm : ∀ x, F (psi x) = psi (F x))
    (s : fixedSubgroup F) : fixedSubgroup F :=
  ⟨psi s, by
    change F (psi (s : D)) = psi (s : D)
    rw [hcomm, show F (s : D) = (s : D) from s.property]⟩

@[simp] theorem fieldParameter_val (F psi : MulAut D)
    (hcomm : ∀ x, F (psi x) = psi (F x)) (s : fixedSubgroup F) :
    (fieldParameter F psi hcomm s : D) = psi (s : D) := rfl

theorem geometric_inverter (T0 : Subgroup D) (n : D)
    (hn : ∀ t : T0, n * (t : D) * n⁻¹ = (t : D)⁻¹)
    (s g : D) (hg : g * s * g⁻¹ ∈ T0) :
    (g⁻¹ * n * g) * s * (g⁻¹ * n * g)⁻¹ = s⁻¹ := by
  have hnt : n * (g * s * g⁻¹) * n⁻¹ = (g * s * g⁻¹)⁻¹ :=
    hn ⟨g * s * g⁻¹, hg⟩
  calc
    (g⁻¹ * n * g) * s * (g⁻¹ * n * g)⁻¹ =
        g⁻¹ * (n * (g * s * g⁻¹) * n⁻¹) * g := by group
    _ = g⁻¹ * (g * s * g⁻¹)⁻¹ * g := by rw [hnt]
    _ = s⁻¹ := by group

theorem geometric_transporter (psi : MulAut D) (p : ℕ) (T0 : Subgroup D)
    (hT0 : ∀ t : T0, psi (t : D) = (t : D) ^ p)
    (s g : D) (hg : g * s * g⁻¹ ∈ T0) :
    ((psi g)⁻¹ * g) * s ^ p * ((psi g)⁻¹ * g)⁻¹ = psi s := by
  have hpow : (g * s * g⁻¹) ^ p = g * s ^ p * g⁻¹ := by
    exact (map_pow (MulAut.conj g) s p).symm
  have hraw : psi g * psi s * (psi g)⁻¹ = g * s ^ p * g⁻¹ := by
    simpa only [map_mul, map_inv, hpow] using hT0 ⟨g * s * g⁻¹, hg⟩
  calc
    ((psi g)⁻¹ * g) * s ^ p * ((psi g)⁻¹ * g)⁻¹ =
        (psi g)⁻¹ * (g * s ^ p * g⁻¹) * psi g := by group
    _ = (psi g)⁻¹ * (psi g * psi s * (psi g)⁻¹) * psi g := by rw [hraw]
    _ = psi s := by group

theorem exists_rational_transporter (F psi : MulAut D)
    (hcomm : ∀ x, F (psi x) = psi (F x)) (p : ℕ) (T0 : Subgroup D)
    (hT0 : ∀ t : T0, psi (t : D) = (t : D) ^ p)
    (s : fixedSubgroup F) (g : D) (hg : g * (s : D) * g⁻¹ ∈ T0)
    (hLang : Function.Surjective (lang (centralizerFrobenius F (s ^ p)))) :
    ∃ v : fixedSubgroup F,
      v * s ^ p * v⁻¹ = fieldParameter F psi hcomm s := by
  let y := fieldParameter F psi hcomm s
  let w : D := (psi g)⁻¹ * g
  have hw : ConjAct.toConjAct w • ((s ^ p : fixedSubgroup F) : D) = (y : D) := by
    change w * (s : D) ^ p * w⁻¹ = psi (s : D)
    exact geometric_transporter psi p T0 hT0 (s : D) g hg
  obtain ⟨u, hu⟩ := @exists_fixed_transporter
    (ConjAct D) _ D (conjugationMulAction (D := D))
    (conjugationAut F) F.toEquiv (conjugation_compatible F)
    ((s ^ p : fixedSubgroup F) : D) (s ^ p).property
    (y : D) y.property (ConjAct.toConjAct w) hw hLang
  have hfixed : F (ConjAct.ofConjAct (u : ConjAct D)) =
      ConjAct.ofConjAct (u : ConjAct D) :=
    congrArg ConjAct.ofConjAct u.property
  refine ⟨⟨ConjAct.ofConjAct (u : ConjAct D), hfixed⟩, Subtype.ext ?_⟩
  change ConjAct.ofConjAct (u : ConjAct D) * (s : D) ^ p *
    (ConjAct.ofConjAct (u : ConjAct D))⁻¹ = (y : D)
  simpa only [ConjAct.smul_def, Subgroup.coe_pow] using hu

theorem power_commutes (psi : MulAut D) (f : ℕ) :
    ∀ x, (psi ^ f) (psi x) = psi ((psi ^ f) x) := by
  intro x
  change ((psi ^ f) * psi) x = (psi * (psi ^ f)) x
  rw [← pow_succ, ← pow_succ']

end Feit.G2IsolatedFieldParameterR30
