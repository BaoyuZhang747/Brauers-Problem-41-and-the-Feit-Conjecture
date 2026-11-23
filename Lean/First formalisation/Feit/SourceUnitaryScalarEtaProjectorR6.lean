import Feit.CenteredUnitaryScalarSUImageR6
import Feit.CenteredUnitaryScalarHeisenbergR6
import Feit.SourceUnitaryScalarProjectorR5

/-!
For the same actual SU constituent chi and GU character Xi, the scalar beta
projector is the constructed eta_H degree times the pairing with the literal
shifted function Xi(z*u). The LiesAbove and both multiplicity-one hypotheses
remain explicit, as does the reviewed general complement-conjugacy input.
No rationality, nonvanishing or primitive-root evaluation of the pairing is
assumed or concluded.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.SourceUnitaryScalarEtaProjectorR6
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarElementR5
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryScalarHeisenbergR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1) (hxne : x ≠ 1)

local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite
    (CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

/-- Literal evaluation of the same Xi on z*u; this is only a function. -/
def shiftedAmbient (Ξ : Irr (unitarySubgroup F K hquad lengths)) :
    CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one → ℂ :=
  fun u => Ξ (specialUnitaryInclusion F K hquad lengths
    (special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths u.val))

variable (χ : Irr (specialUnitarySubgroup F K hquad lengths))
  (Ξ : Irr (unitarySubgroup F K hquad lengths))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((χ : specialUnitarySubgroup F K hquad lengths → ℂ) ∘
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (hΞ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((Ξ : unitarySubgroup F K hquad lengths → ℂ) ∘
      specialUnitaryInclusion F K hquad lengths ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) χ Ξ)

include hΞ hAbove in
theorem beta_etaH_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ
      (lowerElement F K hquad lengths s₀ hp x hx p) =
        ((etaH F K hquad lengths s₀ p x hxne).degree : ℂ) *
          characterInnerProduct (etaH F K hquad lengths s₀ p x hxne : _ → ℂ)
            (shiftedAmbient F K hquad lengths s₀ hp x hx Ξ) := by
  have h := (CenteredUnitaryScalarSUImageR6.normalized_average F K hquad lengths s₀ hp x hx p
    (Ξ : _ → ℂ)).symm.trans
      (original_theta_average F K hquad lengths s₀ p x hxne
        (shiftedAmbient F K hquad lengths s₀ hp x hx Ξ))
  apply (SourceUnitaryScalarProjectorR5.beta_centralizer_formula F K hquad lengths s₀ hp p x hx
    χ Ξ hχ hΞ hAbove input).trans
  convert h using 1
  congr 1
  congr 1
  ext v
  simp

end Feit.SourceUnitaryScalarEtaProjectorR6
