import Feit.SelectedCentralScalarR6
import Feit.CenteredLinearScalarElementR5
import Feit.CenteredUnitaryScalarCentralizerR6
import Feit.CenteredUnitaryUnipotentGenerationR3

/-!
The a=1 central branch of uniform_staircases.tex:192-195. A single centered
Jordan string may have any length; its original one-string scalar is the
literal scalar matrix. Centrality and the selected beta scalar are derived
for the same actual chi/Xi and actual selection. The source primitive-root
central-character evaluation is not supplied or claimed here.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.SourceSingleStringCentralValueR6.Linear
open CenteredJordanSumR2 CenteredBlockScalarCentralizerR3
open CenteredLinearScalarElementR5

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S] [Subsingleton S]
  (lengths : S → ℕ) (s₀ : S) (x : Kˣ)

theorem scalarHom_eq_scalar : scalarHom K lengths s₀ x =
    Matrix.GeneralLinearGroup.scalar (Index lengths) x := by
  apply Units.ext
  change blockScalar lengths (fun s => (coordinates K s₀ x s : K)) =
    Matrix.diagonal (fun _ : Index lengths => (x : K))
  rw [blockScalar_eq_diagonal]
  congr 1
  funext i
  simp [coordinates, Subsingleton.elim i.1 s₀]

theorem scalarHom_mem_center : scalarHom K lengths s₀ x ∈
    Subgroup.center ((Matrix (Index lengths) (Index lengths) K)ˣ) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  rw [scalarHom_eq_scalar]
  exact (Matrix.GeneralLinearGroup.scalar_commute x g).symm

def ambientCentral : Subgroup.center ((Matrix (Index lengths) (Index lengths) K)ˣ) :=
  ⟨scalarHom K lengths s₀ x, scalarHom_mem_center K lengths s₀ x⟩

theorem special_mem_center (hx : x ^ lengths s₀ = 1) :
    special K lengths s₀ x hx ∈ Subgroup.center (Matrix.SpecialLinearGroup (Index lengths) K) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Matrix.SpecialLinearGroup.toGL_injective
  simp only [map_mul, toGL_special]
  exact Subgroup.mem_center_iff.mp (scalarHom_mem_center K lengths s₀ x) _

/-- The manuscript a=1 type has one string of length k, not length one. -/
theorem uniform_one_central (k : ℕ) (y : Kˣ) :
    scalarHom K (UniformStaircaseLengthsR2.lengths k 1) 0 y ∈
      Subgroup.center ((Matrix (Index (UniformStaircaseLengthsR2.lengths k 1))
        (Index (UniformStaircaseLengthsR2.lengths k 1)) K)ˣ) :=
  scalarHom_mem_center K _ 0 y

variable [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (hx : x ^ lengths s₀ = 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index lengths) K))
  (Ξ : Irr ((Matrix (Index lengths) (Index lengths) K)ˣ))
  (hχ : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta K lengths p : SourceLinearStaircaseIsotypicR3.upper K lengths → ℂ)
    ((χ : Matrix.SpecialLinearGroup (Index lengths) K → ℂ) ∘
      (SourceLinearStaircaseIsotypicR3.upper K lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ Ξ)

include hAbove in
theorem beta_central_value :
    SourceLinearStaircaseIsotypicR3.beta K lengths p χ hχ (lowerElement K lengths s₀ p x hx) =
      SourceLinearStaircaseIsotypicR3.beta K lengths p χ hχ 1 *
        (Ξ.realization.centralCharacter (ambientCentral K lengths s₀ x) : ℂ) :=
  SelectedCentralScalarR6.beta_central_value Matrix.SpecialLinearGroup.toGL χ Ξ hAbove
    (SourceLinearStaircaseIsotypicR3.upper K lengths) (SourceLinearStaircaseIsotypicR3.eta K lengths p)
    (SourceLinearStaircaseIsotypicR3.realization_multiplicity K lengths p χ hχ)
    (lowerElement K lengths s₀ p x hx) (ambientCentral K lengths s₀ x) (toGL_special K lengths s₀ x hx)

include hAbove in
theorem beta_central_ratio :
    SourceLinearStaircaseIsotypicR3.beta K lengths p χ hχ (lowerElement K lengths s₀ p x hx) =
      SourceLinearStaircaseIsotypicR3.beta K lengths p χ hχ 1 *
        (Ξ (scalarHom K lengths s₀ x) / (Ξ.degree : ℂ)) :=
  SelectedCentralScalarR6.beta_central_ratio Matrix.SpecialLinearGroup.toGL χ Ξ hAbove
    (SourceLinearStaircaseIsotypicR3.upper K lengths) (SourceLinearStaircaseIsotypicR3.eta K lengths p)
    (SourceLinearStaircaseIsotypicR3.realization_multiplicity K lengths p χ hχ)
    (lowerElement K lengths s₀ p x hx) (ambientCentral K lengths s₀ x) (toGL_special K lengths s₀ x hx)

end Feit.SourceSingleStringCentralValueR6.Linear

namespace Feit.SourceSingleStringCentralValueR6.Unitary
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarElementR5
open CenteredUnitaryUnipotentGenerationR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] [Subsingleton S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s) (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1)

theorem scalarHom_eq_scalar : scalarHom F K hquad lengths s₀ x =
    Matrix.GeneralLinearGroup.scalar (Index lengths) x.val := by
  rw [CenteredUnitaryScalarCentralizerR6.scalarHom_eq_linear]
  exact Linear.scalarHom_eq_scalar K lengths s₀ x.val

theorem special_mem_center : special F K hquad lengths s₀ hp x hx ∈
    Subgroup.center (specialUnitarySubgroup F K hquad lengths) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  change g.val * scalarHom F K hquad lengths s₀ x = scalarHom F K hquad lengths s₀ x * g.val
  rw [scalarHom_eq_scalar]
  exact (Matrix.GeneralLinearGroup.scalar_commute x.val g.val).symm

theorem ambient_mem_center : specialUnitaryInclusion F K hquad lengths
    (special F K hquad lengths s₀ hp x hx) ∈ Subgroup.center (unitarySubgroup F K hquad lengths) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  change g.val * scalarHom F K hquad lengths s₀ x = scalarHom F K hquad lengths s₀ x * g.val
  rw [scalarHom_eq_scalar]
  exact (Matrix.GeneralLinearGroup.scalar_commute x.val g.val).symm

def ambientCentral : Subgroup.center (unitarySubgroup F K hquad lengths) :=
  ⟨specialUnitaryInclusion F K hquad lengths (special F K hquad lengths s₀ hp x hx),
    ambient_mem_center F K hquad lengths s₀ hp x hx⟩

local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (χ : Irr (specialUnitarySubgroup F K hquad lengths))
  (Ξ : Irr (unitarySubgroup F K hquad lengths))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((χ : specialUnitarySubgroup F K hquad lengths → ℂ) ∘
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) χ Ξ)

include hAbove in
theorem beta_central_value :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ
      (lowerElement F K hquad lengths s₀ hp x hx p) =
      SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ 1 *
        (Ξ.realization.centralCharacter (ambientCentral F K hquad lengths s₀ hp x hx) : ℂ) :=
  SelectedCentralScalarR6.beta_central_value (specialUnitaryInclusion F K hquad lengths) χ Ξ hAbove
    (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p)
    (SourceUnitaryStaircaseIsotypicR3.realization_multiplicity F K hquad lengths p χ hχ)
    (lowerElement F K hquad lengths s₀ hp x hx p) (ambientCentral F K hquad lengths s₀ hp x hx) rfl

include hAbove in
theorem beta_central_ratio :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ
      (lowerElement F K hquad lengths s₀ hp x hx p) =
      SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ 1 *
        (Ξ (specialUnitaryInclusion F K hquad lengths (special F K hquad lengths s₀ hp x hx)) /
          (Ξ.degree : ℂ)) :=
  SelectedCentralScalarR6.beta_central_ratio (specialUnitaryInclusion F K hquad lengths) χ Ξ hAbove
    (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p)
    (SourceUnitaryStaircaseIsotypicR3.realization_multiplicity F K hquad lengths p χ hχ)
    (lowerElement F K hquad lengths s₀ hp x hx p) (ambientCentral F K hquad lengths s₀ hp x hx) rfl

end Feit.SourceSingleStringCentralValueR6.Unitary
