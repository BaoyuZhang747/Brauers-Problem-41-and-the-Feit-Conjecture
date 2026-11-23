import Feit.CenteredUnitaryThetaRadicalR3
import Feit.FiniteHeisenbergCharacterR2

/-! The actual irreducible Heisenberg character on the centered signed-unitary
U1. All normal-subgroup, theta-invariance and radical hypotheses are proved
properties of the actual matrices. This constructs the intermediate source
character; it does not assert the later GGGR, selection or matched-pair claim. -/

noncomputable section
namespace Feit.CenteredUnitaryHeisenbergR3
open CenteredUnitaryThetaRadicalR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

instance upper_finite : Finite (upper F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The actual unitary character, chosen from a proved unique existence. -/
def eta : Irr (upper F K hquad lengths) :=
  FiniteHeisenbergCharacterR2.character (normal F K hquad lengths)
    (theta F K hquad lengths p) (theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p)

theorem eta_liesAbove : Irr.LiesAbove (normal F K hquad lengths).subtype
    (FiniteHeisenbergCharacterR2.line (normal F K hquad lengths) (theta F K hquad lengths p))
    (eta F K hquad lengths p) :=
  FiniteHeisenbergCharacterR2.character_liesAbove _ _ _ _ _

theorem liesAbove_iff_eq (χ : Irr (upper F K hquad lengths)) :
    Irr.LiesAbove (normal F K hquad lengths).subtype
      (FiniteHeisenbergCharacterR2.line (normal F K hquad lengths) (theta F K hquad lengths p)) χ ↔
      χ = eta F K hquad lengths p :=
  FiniteHeisenbergCharacterR2.liesAbove_iff_eq _ _ _ _ _ χ

theorem eta_on_normal (v : normal F K hquad lengths) :
    eta F K hquad lengths p (v : upper F K hquad lengths) =
      ((eta F K hquad lengths p).degree : ℂ) * (theta F K hquad lengths p v : ℂ) :=
  FiniteHeisenbergCharacterR2.character_on_normal _ _ _ _ _ v

theorem eta_off_normal (u : upper F K hquad lengths) (hu : u ∉ normal F K hquad lengths) :
    eta F K hquad lengths p u = 0 :=
  FiniteHeisenbergCharacterR2.character_off_normal _ _ _ _ _ u hu

theorem eta_degree_sq : (eta F K hquad lengths p).degree ^ 2 =
    (normal F K hquad lengths).index :=
  FiniteHeisenbergCharacterR2.character_degree_sq _ _ _ _ _

theorem eta_field_character : (eta F K hquad lengths p).field =
    characterField (fun v => (theta F K hquad lengths p v : ℂ)) :=
  FiniteHeisenbergCharacterR2.character_field _ _ _ _ _

theorem exists_unique_with_values :
    ∃! χ : Irr (upper F K hquad lengths),
      Irr.LiesAbove (normal F K hquad lengths).subtype
        (FiniteHeisenbergCharacterR2.line (normal F K hquad lengths) (theta F K hquad lengths p)) χ ∧
      (∀ v : normal F K hquad lengths,
        χ (v : upper F K hquad lengths) = (χ.degree : ℂ) * (theta F K hquad lengths p v : ℂ)) ∧
      (∀ u : upper F K hquad lengths, u ∉ normal F K hquad lengths → χ u = 0) ∧
      χ.degree ^ 2 = (normal F K hquad lengths).index ∧
      χ.field = characterField (fun v => (theta F K hquad lengths p v : ℂ)) :=
  FiniteHeisenbergCharacterR2.exists_unique_with_values (normal F K hquad lengths)
    (theta F K hquad lengths p) (theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p)

end Feit.CenteredUnitaryHeisenbergR3
