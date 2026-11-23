import Feit.GeometricSourceTorusTermsR6
import Feit.DependentBlockDiagonalDetR6
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Block aggregation of the literal cycle torus. A family of actual factor
homomorphisms gives the block representation in the proved total dimension.
Injective factors give an actual subgroup and transport its original torus
character. These are finite matrix statements, with no geometric character
or maximal-torus identification. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceCycleMatrixR6
open GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3

variable {T : Type*} [CommGroup T] (φ : MulAut T) (m n : ℕ)
  [Finite (fixedTorus φ m)] (mu : Labels φ m ℂ n)
  (R : Type*) [CommRing R]

def indexEquiv : (Σ c : Cycle φ m n mu, Fin (cycleDegree φ m n mu c)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using sum_cycleDegree φ m n mu)

variable (ρ : ∀ c : Cycle φ m n mu,
  fixedTorus φ (cycleDegree φ m n mu c) →*
    Matrix.GeneralLinearGroup (Fin (cycleDegree φ m n mu c)) R)

def factorHom : Torus φ m n mu →*
    (∀ c : Cycle φ m n mu, Matrix.GeneralLinearGroup (Fin (cycleDegree φ m n mu c)) R) where
  toFun x c := ρ c (x c)
  map_one' := by funext c; exact map_one (ρ c)
  map_mul' x y := by funext c; exact map_mul (ρ c) (x c) (y c)

def embedding : Torus φ m n mu →* Matrix.GeneralLinearGroup (Fin n) R :=
  (Units.mapEquiv (Matrix.reindexRingEquiv R (indexEquiv φ m n mu)).toMulEquiv).toMonoidHom.comp
    ((DependentBlockDiagonalDetR6.blockHom (fun c : Cycle φ m n mu =>
      Fin (cycleDegree φ m n mu c)) R).comp (factorHom φ m n mu R ρ))

theorem embedding_entry (x : Torus φ m n mu)
    (i j : Σ c : Cycle φ m n mu, Fin (cycleDegree φ m n mu c)) :
    (embedding φ m n mu R ρ x).val (indexEquiv φ m n mu i) (indexEquiv φ m n mu j) =
      Matrix.blockDiagonal' (fun c => (ρ c (x c)).val) i j := by
  simp [embedding, Matrix.reindexRingEquiv, Matrix.reindex_apply,
    DependentBlockDiagonalDetR6.blockHom_val, factorHom]

theorem embedding_injective (hρ : ∀ c, Function.Injective (ρ c)) :
    Function.Injective (embedding φ m n mu R ρ) := by
  apply (Units.mapEquiv (Matrix.reindexRingEquiv R
    (indexEquiv φ m n mu)).toMulEquiv).injective.comp
  apply (DependentBlockDiagonalDetR6.blockHom_injective _ R).comp
  intro x y h
  funext c
  exact hρ c (congrFun h c)

theorem embedding_det (x : Torus φ m n mu) :
    Matrix.GeneralLinearGroup.det (embedding φ m n mu R ρ x) =
      ∏ c, Matrix.GeneralLinearGroup.det (ρ c (x c)) := by
  apply Units.ext
  change (Matrix.reindex (indexEquiv φ m n mu) (indexEquiv φ m n mu)
    (Matrix.blockDiagonal' (fun c => (ρ c (x c)).val))).det =
      ↑(∏ c, Matrix.GeneralLinearGroup.det (ρ c (x c)))
  rw [Matrix.det_reindex_self]
  simp only [Units.coe_prod]
  exact DependentBlockDiagonalDetR6.det_blockDiagonal _ R _

abbrev imageSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  (embedding φ m n mu R ρ).range

def imageEquiv (hρ : ∀ c, Function.Injective (ρ c)) :
    Torus φ m n mu ≃* imageSubgroup φ m n mu R ρ :=
  MulEquiv.ofBijective (embedding φ m n mu R ρ).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (embedding_injective φ m n mu R ρ hρ),
      MonoidHom.rangeRestrict_surjective _⟩

theorem imageEquiv_val (hρ : ∀ c, Function.Injective (ρ c)) (x : Torus φ m n mu) :
    (imageEquiv φ m n mu R ρ hρ x).val = embedding φ m n mu R ρ x := rfl

def transportCharacter (hρ : ∀ c, Function.Injective (ρ c))
    (χ : Torus φ m n mu →* ℂˣ) : imageSubgroup φ m n mu R ρ →* ℂˣ :=
  χ.comp (imageEquiv φ m n mu R ρ hρ).symm.toMonoidHom

theorem transportCharacter_apply (hρ : ∀ c, Function.Injective (ρ c))
    (χ : Torus φ m n mu →* ℂˣ) (x : Torus φ m n mu) :
    transportCharacter φ m n mu R ρ hρ χ (imageEquiv φ m n mu R ρ hρ x) = χ x := by
  change χ ((imageEquiv φ m n mu R ρ hρ).symm (imageEquiv φ m n mu R ρ hρ x)) = χ x
  exact congrArg χ ((imageEquiv φ m n mu R ρ hρ).symm_apply_apply x)

end Feit.GeometricSourceCycleMatrixR6
