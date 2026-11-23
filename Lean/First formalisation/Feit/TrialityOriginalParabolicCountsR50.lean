import Feit.TrialityOriginalPrimaryRadicalR50

/-! The original T3 incidence count. Standard D4 chamber/root data and
the ordinary Levi-parabolic/chamber correspondences remain explicit inputs.
The numbers32 and2 are derived, including the rotated product powers.
No D4 root construction or count32 premise is introduced. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.TrialityOriginalParabolicCountsR50

variable {W C R : Type} [Group W] [Finite C] [Finite R]
    [MulAction W C] [MulAction W R]
    (simple : C × Fin 4 → R)
    (hcov : ∀ (w : W) (c : C) (i : Fin 4), simple (w • c,i)=w • simple (c,i))

/-- Literal chamber/simple-root incidences over one root. -/
abbrev rootIncidence (r : R) := {x : C × Fin 4 // simple x=r}

/-- The Weyl action constructs uniform root fibres. -/
def rootIncidenceEquiv (r t : R) (w : W) (hw : w • r=t) :
    rootIncidence simple r ≃ rootIncidence simple t :=
  (Equiv.prodCongr (MulAction.toPermHom W C w) (Equiv.refl (Fin 4))).subtypeEquiv
    (fun x => by
      change simple x=r ↔ simple (w • x.1,x.2)=t
      rw [hcov,←hw]
      exact ⟨fun h => congrArg (fun z : R => w • z) h,
        fun h => (MulAction.toPermHom W R w).injective h⟩)

include hcov in
theorem original_root_incidence_card
    (htrans : ∀ r t : R, ∃ w : W, w • r=t)
    (hC : Nat.card C=192) (hR : Nat.card R=24) (r : R) :
    Nat.card (rootIncidence simple r)=32 := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  have hf (t : R) : Nat.card (rootIncidence simple t)=
      Nat.card (rootIncidence simple r) := by
    obtain ⟨w,hw⟩ := htrans t r
    exact Nat.card_congr (rootIncidenceEquiv simple hcov t r w hw)
  have ht : Nat.card (C × Fin 4)=24*Nat.card (rootIncidence simple r) := by
    calc
      Nat.card (C × Fin 4)=Nat.card (Σ t : R, rootIncidence simple t) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv simple)).symm
      _ = ∑ t : R, Nat.card (rootIncidence simple t) := Nat.card_sigma
      _ = ∑ _t : R, Nat.card (rootIncidence simple r) :=
        Finset.sum_congr rfl (fun t _ => hf t)
      _ = 24*Nat.card (rootIncidence simple r) := by
        simp only [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,
          hR,nsmul_eq_mul,Nat.cast_id]
  rw [Nat.card_prod,Nat.card_fin,hC] at ht
  omega

include hcov in
/-- The two signs and the order-two Levi Weyl group are counted on the
same ordinary chamber/parabolic correspondence. -/
theorem original_a1_parabolics_card
    (htrans : ∀ r t : R, ∃ w : W, w • r=t)
    (hC : Nat.card C=192) (hR : Nat.card R=24)
    (r negR : R) {P : Type} [Finite P]
    (e : P × Fin 2 ≃ rootIncidence simple r ⊕ rootIncidence simple negR) :
    Nat.card P=32 := by
  have he := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_fin,Nat.card_sum,
    original_root_incidence_card simple hcov htrans hC hR r,
    original_root_incidence_card simple hcov htrans hC hR negR] at he
  omega

/-- The two normalized directions on an ordinary real cocharacter line. -/
def LineRay := {z : ℤ // z=1 ∨ z=-1}

def lineRayEquiv : LineRay ≃ Bool where
  toFun z := if z.val=1 then true else false
  invFun b := if b then ⟨1,Or.inl rfl⟩ else ⟨-1,Or.inr rfl⟩
  left_inv z := by
    rcases z with ⟨z,hz⟩
    rcases hz with rfl | rfl <;> apply Subtype.ext <;> rfl
  right_inv b := by cases b <;> decide

theorem lineRay_card : Nat.card LineRay=2 := by
  rw [Nat.card_congr lineRayEquiv,Nat.card_eq_fintype_card]
  decide

theorem original_a1three_parabolics_card {P : Type} (e : P ≃ LineRay) :
    Nat.card P=2 :=
  (Nat.card_congr e).trans lineRay_card

include hcov in
theorem original_a1_rotated_count
    (htrans : ∀ r t : R, ∃ w : W, w • r=t)
    (hC : Nat.card C=192) (hR : Nat.card R=24)
    (r negR : R) {P Pbar : Type} [Finite P]
    (e : P × Fin 2 ≃ rootIncidence simple r ⊕ rootIncidence simple negR)
    (f : ℕ) (eProduct : Pbar ≃ (Fin f → P)) :
    Nat.card Pbar=32^f := by
  rw [Nat.card_congr eProduct,Nat.card_fun,Nat.card_fin,
    original_a1_parabolics_card simple hcov htrans hC hR r negR e]

theorem original_a1three_rotated_count {P Pbar : Type}
    (e : P ≃ LineRay) (f : ℕ) (eProduct : Pbar ≃ (Fin f → P)) :
    Nat.card Pbar=2^f := by
  rw [Nat.card_congr eProduct,Nat.card_fun,Nat.card_fin,
    original_a1three_parabolics_card e]

#check original_root_incidence_card
#check original_a1_parabolics_card
#check original_a1three_parabolics_card
#check original_a1_rotated_count
#check original_a1three_rotated_count
end Feit.TrialityOriginalParabolicCountsR50
