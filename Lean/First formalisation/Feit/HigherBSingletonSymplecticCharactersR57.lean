import Feit.HigherBSingletonSymplecticFactorsR57
import Feit.OrdinaryExternalProductActionsR6

/-! Actual irreducible characters on the SAME involution centralizer.
The two factors are its literal paired-form groups. Their given irreducible
characters form the retained external product, pulled back through the actual
block equivalence. Rational values and coefficient fixation follow from the
corresponding factor data. No unipotent classification, original rational-form
identification, Jordan/SV applicability or Spin/series/trace data is asserted. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups Classical
namespace Feit.HigherBSingletonSymplecticCharactersR57
open Matrix HigherBSingletonDualSymplecticR56 HigherBSingletonSymplecticFieldR57
open HigherBSingletonSymplecticFactorsR57 MatrixGraphFrobeniusR3
open OrdinaryExternalProductIrrR6 VirtualFiberProduct

variable (K : Type) [Field K] (u v : ℕ)

private theorem factorForm_coefficients (sigma : K ≃+* K) (s : Bool) :
    (factorForm K u v s).map sigma = factorForm K u v s := by
  cases s <;> exact pairedForm_coefficients K _ sigma

private theorem factor_coefficients_mem (sigma : K ≃+* K) (s : Bool)
    (g : factorGroup K u v s) : coefficients sigma g.val ∈ factorGroup K u v s := by
  have hg : g.val.valᵀ * factorForm K u v s * g.val.val = factorForm K u v s := g.property
  have he := congrArg sigma.mapMatrix hg
  simp only [map_mul] at he
  change (g.val.valᵀ).map sigma * (factorForm K u v s).map sigma * g.val.val.map sigma =
    (factorForm K u v s).map sigma at he
  rw [Matrix.transpose_map, factorForm_coefficients] at he
  exact he

/-- Coefficient action on each actual paired-form factor. -/
def factorField (sigma : K ≃+* K) (s : Bool) : MulAut (factorGroup K u v s) where
  toFun g := ⟨coefficients sigma g.val, factor_coefficients_mem K u v sigma s g⟩
  invFun g := ⟨coefficients sigma.symm g.val, factor_coefficients_mem K u v sigma.symm s g⟩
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

theorem factorField_matrix (sigma : K ≃+* K) (s : Bool) (g : factorGroup K u v s) :
    (factorField K u v sigma s g).val.val = g.val.val.map sigma := rfl

private def boolProduct {A : Bool → Type} [∀ s, Group (A s)] :
    (∀ s, A s) ≃* A false × A true where
  toFun f := (f false, f true)
  invFun x s := match s with | false => x.1 | true => x.2
  left_inv f := by funext s; cases s <;> rfl
  right_inv x := rfl
  map_mul' f g := rfl

/-- The actual centralizer chart with its two labelled factors retained. -/
def centralizerProduct (h2 : (2 : K) ≠ 0) :
    Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)) ≃*
      factorGroup K u v false × factorGroup K u v true :=
  (centralizerEquiv K u v h2).trans boolProduct

theorem centralizerEquiv_field (h2 : (2 : K) ≠ 0) (sigma : K ≃+* K)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)))
    (s : Bool) :
    centralizerEquiv K u v h2 (centralizerField K u v sigma g) s =
      factorField K u v sigma s (centralizerEquiv K u v h2 g s) := by
  apply Subtype.ext
  apply Units.ext
  exact centralizerEquiv_coefficients K u v h2 sigma g s

variable [Finite K]

/-- The literal product character on the SAME full parameter centralizer. -/
def centralizerCharacter (h2 : (2 : K) ≠ 0)
    (chi : Irr (factorGroup K u v false)) (eta : Irr (factorGroup K u v true)) :
    Irr (Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v))) :=
  pullbackIrr (centralizerProduct K u v h2) (product chi eta)

theorem centralizerCharacter_apply (h2 : (2 : K) ≠ 0)
    (chi : Irr (factorGroup K u v false)) (eta : Irr (factorGroup K u v true))
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v))) :
    centralizerCharacter K u v h2 chi eta g =
      chi (centralizerEquiv K u v h2 g false) * eta (centralizerEquiv K u v h2 g true) := by
  rw [centralizerCharacter, pullbackIrr_apply]
  exact product_apply _ _ _ _

theorem centralizerCharacter_eq_iff (h2 : (2 : K) ≠ 0)
    (chi chi' : Irr (factorGroup K u v false)) (eta eta' : Irr (factorGroup K u v true)) :
    centralizerCharacter K u v h2 chi eta = centralizerCharacter K u v h2 chi' eta' ↔
      chi = chi' ∧ eta = eta' := by
  constructor
  · intro h
    apply (OrdinaryExternalProductActionsR6.product_eq_iff chi chi' eta eta').mp
    apply Irr.ext
    intro x
    have hx := congrArg (fun c : Irr (Subgroup.centralizer
      ({originalParameter K u v} : Set (symplectic K u v))) =>
      c ((centralizerProduct K u v h2).symm x)) h
    simpa only [centralizerCharacter, pullbackIrr_apply, MulEquiv.apply_symm_apply] using hx
  · rintro ⟨rfl,rfl⟩
    rfl

theorem centralizerCharacter_rational (h2 : (2 : K) ≠ 0)
    (chi : Irr (factorGroup K u v false)) (eta : Irr (factorGroup K u v true))
    (hc : ∀ x, ∃ c : ℚ, chi x = (c : ℂ))
    (he : ∀ x, ∃ c : ℚ, eta x = (c : ℂ)) :
    ∀ g, ∃ c : ℚ, centralizerCharacter K u v h2 chi eta g = (c : ℂ) := by
  intro g
  obtain ⟨a,ha⟩ := hc (centralizerEquiv K u v h2 g false)
  obtain ⟨b,hb⟩ := he (centralizerEquiv K u v h2 g true)
  refine ⟨a*b, ?_⟩
  rw [centralizerCharacter_apply, ha, hb, Rat.cast_mul]

theorem centralizerCharacter_field (h2 : (2 : K) ≠ 0) (sigma : K ≃+* K)
    (chi : Irr (factorGroup K u v false)) (eta : Irr (factorGroup K u v true))
    (hc : ∀ x, chi (factorField K u v sigma false x) = chi x)
    (he : ∀ x, eta (factorField K u v sigma true x) = eta x) :
    ∀ g, centralizerCharacter K u v h2 chi eta (centralizerField K u v sigma g) =
      centralizerCharacter K u v h2 chi eta g := by
  intro g
  simp only [centralizerCharacter_apply, centralizerEquiv_field, hc, he]

end Feit.HigherBSingletonSymplecticCharactersR57
