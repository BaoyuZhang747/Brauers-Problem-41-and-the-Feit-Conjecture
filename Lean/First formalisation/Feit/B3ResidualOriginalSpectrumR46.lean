import Feit.B3EighthResidualCasesR45
import Feit.B3ResidualPlaneRestrictionR46

/-! The original residual spectral alternatives now supply the centralizer
bound used in U4. The identity case is proved on the SAME residual matrix
in its actual eigenbasis. In either nonidentity case the precise general
plane/line restriction from Wall and the published O2 order are consumed;
the cardinality of the SO3 centralizer is never an input. The actual
residual coordinates and the plane classification remain explicit source
applications and must be identified with the original seven-space. -/
noncomputable section
open scoped Classical
set_option Elab.async false
namespace Feit.B3ResidualOriginalSpectrumR46
open Matrix B3EighthSpectralDimensionsR45 B3EighthResidualCasesR45
open ProjectiveDiagonalCentralizerR6 (diagonalUnit)

structure PlaneRestriction {F R : Type*} [Field F] [Group R]
    (SO : Subgroup R) (r : R) (q : ℕ) where
  P : Type
  [groupP : Group P]
  restrict : (SO ⊓ Subgroup.centralizer ({r} : Set R) : Subgroup R) →* P × Fˣ
  injective : Function.Injective restrict
  determinant : P →* Fˣ
  determinant_one : ∀ x, determinant (restrict x).1 * (restrict x).2 = 1
  order : Nat.card P ∣ 2 * (q - 1) ∨ Nat.card P ∣ 2 * (q + 1)

attribute [instance] PlaneRestriction.groupP

theorem PlaneRestriction.card_divides {F R : Type*} [Field F] [Group R]
    {SO : Subgroup R} {r : R} {q : ℕ} (P : PlaneRestriction (F := F) SO r q) :
    Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q - 1) ∨
    Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q + 1) :=
  B3ResidualPlaneRestrictionR46.actual_centralizer_card SO r P.restrict P.injective
    P.determinant P.determinant_one q P.order

theorem residual_exponents_zero (e : Fin 7 → Fin 8) (index : Fin 3 → Fin 7)
    (heven : ∀ j, (e (index j)).val % 2 = 0)
    (h2 : B3EighthSpectralDimensionsR45.multiplicity e 2 = 0) (h4 : B3EighthSpectralDimensionsR45.multiplicity e 4 = 0)
    (h6 : B3EighthSpectralDimensionsR45.multiplicity e 6 = 0) : ∀ j, e (index j) = 0 := by
  intro j
  have hp := multiplicity_positive e (index j)
  have hj := heven j
  have hl := (e (index j)).isLt
  have hv : (e (index j)).val = 0 ∨ (e (index j)).val = 2 ∨
      (e (index j)).val = 4 ∨ (e (index j)).val = 6 := by omega
  rcases hv with hv | hv | hv | hv
  · exact Fin.ext hv
  · have he : e (index j) = 2 := Fin.ext hv
    rw [he, h2] at hp
    omega
  · have he : e (index j) = 4 := Fin.ext hv
    rw [he, h4] at hp
    omega
  · have he : e (index j) = 6 := Fin.ext hv
    rw [he, h6] at hp
    omega

theorem residual_identity {L R : Type*} [Field L] [Group R]
    (rho : R →* GL (Fin 3) L) (hinj : Function.Injective rho) (r : R)
    (zeta : Lˣ) (e : Fin 7 → Fin 8) (index : Fin 3 → Fin 7)
    (heven : ∀ j, (e (index j)).val % 2 = 0) (k : GL (Fin 3) L)
    (hdiag : rho r = k * diagonalUnit L (Fin 3) (fun j => zeta ^ (e (index j)).val) * k⁻¹)
    (h2 : B3EighthSpectralDimensionsR45.multiplicity e 2 = 0) (h4 : B3EighthSpectralDimensionsR45.multiplicity e 4 = 0)
    (h6 : B3EighthSpectralDimensionsR45.multiplicity e 6 = 0) : r = 1 := by
  have he := residual_exponents_zero e index heven h2 h4 h6
  have hd : diagonalUnit L (Fin 3) (fun j => zeta ^ (e (index j)).val) = 1 := by
    apply Units.ext
    change Matrix.diagonal (fun j => ((zeta ^ (e (index j)).val : Lˣ) : L)) = 1
    rw [Matrix.diagonal_eq_one]
    funext j
    simp only [he, Fin.val_zero, pow_zero, Units.val_one, Pi.one_apply]
  apply hinj
  rw [hdiag, hd, mul_one, mul_inv_cancel, map_one]

theorem original_spectrum {F L R : Type} [Field F] [Field L] [Group R]
    (q : ℕ) (SO : Subgroup R) (r : R) (scalar : Fˣ →* R)
    (rho : R →* GL (Fin 3) L) (hinj : Function.Injective rho)
    (zeta : Lˣ) (e : Fin 7 → Fin 8) (index : Fin 3 → Fin 7)
    (heven : ∀ j, (e (index j)).val % 2 = 0) (k : GL (Fin 3) L)
    (hdiag : rho r = k * diagonalUnit L (Fin 3) (fun j => zeta ^ (e (index j)).val) * k⁻¹)
    (hcases : ResidualCases e)
    (hminus : B3EighthSpectralDimensionsR45.multiplicity e 0 = 1 → B3EighthSpectralDimensionsR45.multiplicity e 2 = 0 →
      B3EighthSpectralDimensionsR45.multiplicity e 4 = 2 → B3EighthSpectralDimensionsR45.multiplicity e 6 = 0 →
      Nonempty (PlaneRestriction (F := F) SO r q))
    (hfourth : B3EighthSpectralDimensionsR45.multiplicity e 0 = 1 → B3EighthSpectralDimensionsR45.multiplicity e 2 = 1 →
      B3EighthSpectralDimensionsR45.multiplicity e 4 = 0 → B3EighthSpectralDimensionsR45.multiplicity e 6 = 1 →
      Nonempty (PlaneRestriction (F := F) SO r q)) :
    (∃ a, r = scalar a) ∨
      (Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q - 1) ∨
       Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q + 1)) := by
  rcases hcases with ⟨_,h2,h4,h6⟩ | ⟨h0,h2,h4,h6⟩ | ⟨h0,h2,h4,h6⟩
  · exact Or.inl ⟨1, (residual_identity rho hinj r zeta e index heven k hdiag h2 h4 h6).trans
      (map_one scalar).symm⟩
  · obtain ⟨P⟩ := hminus h0 h2 h4 h6
    exact Or.inr P.card_divides
  · obtain ⟨P⟩ := hfourth h0 h2 h4 h6
    exact Or.inr P.card_divides

end Feit.B3ResidualOriginalSpectrumR46
