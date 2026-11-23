import Feit.B3EightPrimeCentralizerR45

/-! The original residual centralizer is special orthogonal. Wall's
perpendicular primary restriction gives a plane action and a line action;
determinant one determines the latter from the former. Thus the ACTUAL
special-orthogonal centralizer injects into the plane orthogonal group.
The cited two-dimensional group order now gives the required divisibility,
without assuming the three-dimensional centralizer order as an input.
The plane and restriction maps must come from the SAME original residual
primary decomposition. General Wall restriction and plane group orders
remain precise established background inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ResidualPlaneRestrictionR46

variable {F C P R : Type*} [Field F] [Group C] [Group P] [Group R]

theorem plane_projection_injective
    (restriction : C →* P × Fˣ)
    (hinj : Function.Injective restriction) (planeDet : P →* Fˣ)
    (hdet : ∀ x, planeDet (restriction x).1 * (restriction x).2 = 1) :
    Function.Injective ((MonoidHom.fst P Fˣ).comp restriction) := by
  intro x y h
  apply hinj
  apply Prod.ext
  · exact h
  · have hx := hdet x
    have hy := hdet y
    change (restriction x).1 = (restriction y).1 at h
    rw [h] at hx
    exact mul_left_cancel (hx.trans hy.symm)

theorem actual_centralizer_card
    (SO : Subgroup R) (r : R)
    (restriction : (SO ⊓ Subgroup.centralizer ({r} : Set R) : Subgroup R) →* P × Fˣ)
    (hinj : Function.Injective restriction) (planeDet : P →* Fˣ)
    (hdet : ∀ x, planeDet (restriction x).1 * (restriction x).2 = 1)
    (q : ℕ) (hplane : Nat.card P ∣ 2 * (q - 1) ∨ Nat.card P ∣ 2 * (q + 1)) :
    Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q - 1) ∨
    Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q + 1) := by
  have hd := Subgroup.card_dvd_of_injective
    ((MonoidHom.fst P Fˣ).comp restriction)
    (plane_projection_injective restriction hinj planeDet hdet)
  exact hplane.elim (fun h => Or.inl (hd.trans h)) (fun h => Or.inr (hd.trans h))

end Feit.B3ResidualPlaneRestrictionR46
