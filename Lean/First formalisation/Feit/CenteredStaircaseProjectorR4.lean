import Feit.EmbeddedHeisenbergProjectorR4
import Feit.SourceLinearStaircaseIsotypicR3
import Feit.SourceUnitaryStaircaseIsotypicR3

/-!
# Exact original linear and signed-unitary staircase projector values

The beta in these formulas is the existing actual isotypic lower irreducible
on the same SL/SU and the same original ambient character. The raw normal
subgroup is the literal U2 inside U1, and theta is its constructed trace
character. Multiplicity one remains explicit; no rationality or value premise
is introduced. The normalization is exactly 1/|U2|.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredStaircaseProjectorR4.Linear
open SourceLinearStaircaseIsotypicR3

variable (K : Type) [Field K] [Finite K]
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

local notation "N" => CenteredUnipotentHeisenbergR2.normal K lengths
local notation "θ" => CenteredUnipotentHeisenbergR2.theta K lengths p
local notation "j" => CenteredLinearEmbeddedPairR3.inclusion K lengths
local instance : Fintype N := Fintype.ofFinite N

theorem projector_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Ambient K lengths) V) :
    IsotypicStabilizerTraceR2.projector ρ (upper K lengths) (eta K lengths p) =
      (Nat.card N : ℂ)⁻¹ • ∑ n : N, (θ n⁻¹ : ℂ) • ρ (j n.val) :=
  EmbeddedHeisenbergProjectorR4.projector_eq j
    (CenteredLinearEmbeddedPairR3.inclusion_injective K lengths) N θ
    (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (CenteredUnipotentHeisenbergR2.commutator_mem_normal K lengths)
    (CenteredUnipotentHeisenbergR2.theta_radical K lengths p) ρ

theorem beta_formula (χ : Irr (Ambient K lengths))
    (hmult : characterInnerProduct (eta K lengths p : upper K lengths → ℂ)
      ((χ : Ambient K lengths → ℂ) ∘ (upper K lengths).subtype) = 1)
    (m : lower K lengths p) :
    beta K lengths p χ hmult m =
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, (θ n⁻¹ : ℂ) * χ (m.val * j n.val) := by
  have h := EmbeddedHeisenbergProjectorR4.beta_formula j
    (CenteredLinearEmbeddedPairR3.inclusion_injective K lengths) N θ
    (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (CenteredUnipotentHeisenbergR2.commutator_mem_normal K lengths)
    (CenteredUnipotentHeisenbergR2.theta_radical K lengths p) χ.realization.representation
    (realization_multiplicity K lengths p χ hmult) m
  have hχ : χ.realization.representation.character = (χ : Ambient K lengths → ℂ) :=
    χ.realization_character
  simpa only [SourceLinearStaircaseIsotypicR3.beta, SourceLinearStaircaseIsotypicR3.eta, SourceLinearStaircaseIsotypicR3.upper, CenteredLinearEmbeddedPairR3.embeddedEta] using h.trans (by rw [hχ])

end Feit.CenteredStaircaseProjectorR4.Linear

namespace Feit.CenteredStaircaseProjectorR4.Unitary
open SourceUnitaryStaircaseIsotypicR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Finite (Ambient F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local notation "N" => CenteredUnitaryThetaRadicalR3.normal F K hquad lengths
local notation "θ" => CenteredUnitaryThetaRadicalR3.theta F K hquad lengths p
local notation "j" => CenteredUnitaryNoncentralR3.toSpecialUnitary F K hquad lengths 1 zero_lt_one
local instance : Fintype N := Fintype.ofFinite N

theorem projector_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Ambient F K hquad lengths) V) :
    IsotypicStabilizerTraceR2.projector ρ (upper F K hquad lengths) (eta F K hquad lengths p) =
      (Nat.card N : ℂ)⁻¹ • ∑ n : N, (θ n⁻¹ : ℂ) • ρ (j n.val) :=
  EmbeddedHeisenbergProjectorR4.projector_eq j
    (CenteredUnitaryNoncentralR3.toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one) N θ
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad lengths)
    (CenteredUnitaryThetaRadicalR3.theta_radical F K hquad lengths p) ρ

theorem beta_formula (χ : Irr (Ambient F K hquad lengths))
    (hmult : characterInnerProduct (eta F K hquad lengths p : upper F K hquad lengths → ℂ)
      ((χ : Ambient F K hquad lengths → ℂ) ∘ (upper F K hquad lengths).subtype) = 1)
    (m : lower F K hquad lengths p) :
    beta F K hquad lengths p χ hmult m =
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, (θ n⁻¹ : ℂ) * χ (m.val * j n.val) := by
  have h := EmbeddedHeisenbergProjectorR4.beta_formula j
    (CenteredUnitaryNoncentralR3.toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one) N θ
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad lengths)
    (CenteredUnitaryThetaRadicalR3.theta_radical F K hquad lengths p) χ.realization.representation
    (realization_multiplicity F K hquad lengths p χ hmult) m
  have hχ : χ.realization.representation.character = (χ : Ambient F K hquad lengths → ℂ) :=
    χ.realization_character
  simpa only [SourceUnitaryStaircaseIsotypicR3.beta, SourceUnitaryStaircaseIsotypicR3.eta, SourceUnitaryStaircaseIsotypicR3.upper, CenteredUnitaryNoncentralR3.specialUnitaryFiltration, UnipotentCharacterCoordinatesR3.specialUnitaryCharacter, UnipotentCharacterCoordinatesR3.specialUnitaryEquiv, CenteredUnitaryHeisenbergR3.eta, EmbeddedHeisenbergInductionR3.imageEta, EmbeddedHeisenbergInductionR3.upperEquiv] using h.trans (by rw [hχ])

end Feit.CenteredStaircaseProjectorR4.Unitary
