import Feit.HigherBSingletonDualSymplecticR56
import Feit.B3ConnectedOriginalJordanR50

/-! Coefficient action on the SAME split symplectic group and the centralizer
of its original involution. The form and parameter are fixed by construction.
The Jordan source constructor removes its arbitrary centralizerField choice;
all actual unipotent, label, character, ordinary covariance and SV applicability
data remain explicit on this literal action. No original rational-form or
Spin/trace interpretation is inferred. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups Classical
namespace Feit.HigherBSingletonSymplecticFieldR57
open Matrix HigherBSingletonDualSymplecticR56 MatrixGraphFrobeniusR3

variable (K : Type) [Field K]

theorem pairedForm_coefficients (r : ℕ) (sigma : K ≃+* K) :
    (pairedForm K r).map sigma = pairedForm K r := by
  have hz : (0 : Matrix (Fin r) (Fin r) K).map sigma = 0 := map_zero sigma.mapMatrix
  have ho : (1 : Matrix (Fin r) (Fin r) K).map sigma = 1 := map_one sigma.mapMatrix
  have hn : (-1 : Matrix (Fin r) (Fin r) K).map sigma = -1 := by
    change sigma.mapMatrix (-1) = -1
    rw [map_neg, map_one]
  have hb : ((Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)).map sigma =
      Matrix.fromBlocks 0 (-1) 1 0 := by
    rw [Matrix.fromBlocks_map, hz, hn, ho]
  unfold pairedForm
  change (((Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)).submatrix _ _).map sigma =
    (Matrix.fromBlocks 0 (-1) 1 0).submatrix _ _
  rw [← Matrix.submatrix_map, hb]

theorem form_coefficients (u v : ℕ) (sigma : K ≃+* K) :
    (form K u v).map sigma = form K u v := by
  unfold form
  rw [Matrix.blockDiagonal'_map _ sigma (map_zero sigma)]
  congr 1
  funext s
  cases s <;> exact pairedForm_coefficients K _ sigma

theorem coefficients_mem (u v : ℕ) (sigma : K ≃+* K)
    (g : GL (Index u v) K) (hg : g ∈ symplectic K u v) :
    coefficients sigma g ∈ symplectic K u v := by
  change g.valᵀ * form K u v * g.val = form K u v at hg
  have he := congrArg sigma.mapMatrix hg
  simp only [map_mul] at he
  change (g.valᵀ).map sigma * (form K u v).map sigma * g.val.map sigma =
    (form K u v).map sigma at he
  rw [Matrix.transpose_map, form_coefficients] at he
  exact he

/-- The actual coefficient automorphism of the specified symplectic group. -/
def fieldAction (u v : ℕ) (sigma : K ≃+* K) : MulAut (symplectic K u v) where
  toFun g := ⟨coefficients sigma g.val, coefficients_mem K u v sigma g.val g.property⟩
  invFun g := ⟨coefficients sigma.symm g.val, coefficients_mem K u v sigma.symm g.val g.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [coefficients_val]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [coefficients_val]
  map_mul' g h := by apply Subtype.ext; exact map_mul (coefficients sigma) g.val h.val

theorem fieldAction_matrix (u v : ℕ) (sigma : K ≃+* K) (g : symplectic K u v) :
    (representation K u v (fieldAction K u v sigma g)).val =
      (representation K u v g).val.map sigma := rfl

theorem fieldAction_parameter (u v : ℕ) (sigma : K ≃+* K) :
    fieldAction K u v sigma (originalParameter K u v) = originalParameter K u v := by
  apply Subtype.ext
  apply Units.ext
  exact originalParameter_coefficients K u v sigma

theorem fieldAction_centralNegative (u v : ℕ) (sigma : K ≃+* K) :
    fieldAction K u v sigma (centralNegative K u v) = centralNegative K u v := by
  apply Subtype.ext
  apply Units.ext
  exact centralNegative_coefficients K u v sigma

private theorem fieldAction_mem_centralizer (u v : ℕ) (sigma : K ≃+* K)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v))) :
    fieldAction K u v sigma g.val ∈
      Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)) := by
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  have he := congrArg (fieldAction K u v sigma)
    (Subgroup.mem_centralizer_singleton_iff.mp g.property)
  simpa only [map_mul, fieldAction_parameter] using he

/-- The same coefficient action restricted to the same parameter centralizer. -/
def centralizerField (u v : ℕ) (sigma : K ≃+* K) :
    MulAut (Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v))) where
  toFun g := ⟨fieldAction K u v sigma g.val, fieldAction_mem_centralizer K u v sigma g⟩
  invFun g := ⟨fieldAction K u v sigma.symm g.val, fieldAction_mem_centralizer K u v sigma.symm g⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [fieldAction, coefficients_val]
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [fieldAction, coefficients_val]
  map_mul' g h := by apply Subtype.ext; exact map_mul (fieldAction K u v sigma) g.val h.val

theorem centralizerField_value (u v : ℕ) (sigma : K ≃+* K)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v))) :
    (centralizerField K u v sigma g).val = fieldAction K u v sigma g.val := rfl

/-- Assemble the precise retained Jordan source from actual character data
on the constructed coefficient action. The field map is no longer an input. -/
def toSource {T I : Type*} [Group T] (u v : ℕ)
    (sigma : K ≃+* K) (phi : MulAut T)
    (character : I → Irr T)
    (unipotent : I → Irr (Subgroup.centralizer
    ({originalParameter K u v} : Set (symplectic K u v))))
    (unipotent_injective : Function.Injective unipotent)
    (unipotent_rational : ∀ i x, ∃ c : ℚ, unipotent i x = (c : ℂ))
    (conjugationLabel : symplectic K u v → Equiv.Perm I)
    (coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm I)
    (conjugation_character : ∀ (w : Subgroup.centralizer
      ({originalParameter K u v} : Set (symplectic K u v))) i x,
    unipotent (conjugationLabel w.val i) x = unipotent i (w*x*w⁻¹))
    (coefficient_character : ∀ tau i x,
    unipotent (coefficientLabel tau i) x = tau (unipotent i x))
    (fieldLabel : Equiv.Perm I)
    (field_unipotent : ∀ i x,
    unipotent i (centralizerField K u v sigma x) = unipotent i x)
    (field_character : ∀ i x,
    unipotent (fieldLabel i) x = unipotent i (centralizerField K u v sigma x))
    (ordinary_covariance : ∀ i g, character i g = character (fieldLabel i) (phi.symm g))
    (sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Monoid.exponent T) ∧
      G2IsolatedJordanAdapterR30.RootPower (Monoid.exponent T) tau r ∧
      (∃ w : symplectic K u v,
        w * originalParameter K u v * w⁻¹ = (originalParameter K u v)^r) ∧
      ∀ w : symplectic K u v,
        w * originalParameter K u v * w⁻¹ = (originalParameter K u v)^r →
          conjugationLabel w i = coefficientLabel tau i) →
      (character i).field ≤ ⊥)
    : B3ConnectedOriginalJordanR50.Source (I := I) (originalParameter K u v) phi where
  character := character
  unipotent := unipotent
  unipotent_injective := unipotent_injective
  unipotent_rational := unipotent_rational
  conjugationLabel := conjugationLabel
  coefficientLabel := coefficientLabel
  conjugation_character := conjugation_character
  coefficient_character := coefficient_character
  centralizerField := centralizerField K u v sigma
  fieldLabel := fieldLabel
  field_unipotent := field_unipotent
  field_character := field_character
  ordinary_covariance := ordinary_covariance
  sv_criterion := sv_criterion

end Feit.HigherBSingletonSymplecticFieldR57
