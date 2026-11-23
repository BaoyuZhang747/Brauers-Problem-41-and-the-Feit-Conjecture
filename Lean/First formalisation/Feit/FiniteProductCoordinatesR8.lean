import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.Data.Fin.Basic

/-! Actual coordinate regrouping isomorphisms for the skew orbit diagram:
separate the first coordinate, and commute a finite product with a binary
product. No algebraic quotient or geometric-point argument is involved. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.FiniteProductCoordinatesR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

def splitHom (r : ℕ) (X : Fin (r+1) → C) :
    (∏ᶜ X) ⟶ X 0 ⨯ (∏ᶜ fun i : Fin r=>X i.succ) :=
  prod.lift (Pi.π X 0) (Pi.lift (fun i : Fin r=>Pi.π X i.succ))

def splitInv (r : ℕ) (X : Fin (r+1) → C) :
    X 0 ⨯ (∏ᶜ fun i : Fin r=>X i.succ) ⟶ ∏ᶜ X :=
  Pi.lift (fun i=>Fin.cases prod.fst (fun j=>prod.snd ≫ Pi.π (fun t : Fin r=>X t.succ) j) i)

def splitIso (r : ℕ) (X : Fin (r+1) → C) :
    (∏ᶜ X) ≅ X 0 ⨯ (∏ᶜ fun i : Fin r=>X i.succ) where
  hom := splitHom r X
  inv := splitInv r X
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Category.assoc,splitHom,splitInv,Pi.lift_π,Fin.cases_zero,
        prod.lift_fst,Category.id_comp]
    · simp only [Category.assoc,splitHom,splitInv,Pi.lift_π,Fin.cases_succ,
        prod.lift_snd_assoc,Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · simp only [Category.assoc,splitHom,splitInv,prod.lift_fst,Pi.lift_π,
        Fin.cases_zero,Category.id_comp]
    · apply Pi.hom_ext
      intro i
      simp only [Category.assoc,splitHom,splitInv,prod.lift_snd_assoc,Pi.lift_π,
        Fin.cases_succ,Category.id_comp]

theorem splitIso_first (r : ℕ) (X : Fin (r+1) → C) :
    (splitIso r X).hom ≫ prod.fst=Pi.π X 0 := prod.lift_fst _ _

theorem splitIso_tail (r : ℕ) (X : Fin (r+1) → C) (i : Fin r) :
    (splitIso r X).hom ≫ prod.snd ≫ Pi.π (fun t : Fin r=>X t.succ) i=Pi.π X i.succ := by
  simp only [splitIso,splitHom,prod.lift_snd_assoc,Pi.lift_π]

variable (D : Type) [Fintype D] (X Y : D → C)

def pairingHom : (∏ᶜ fun d=>X d ⨯ Y d) ⟶ (∏ᶜ X) ⨯ (∏ᶜ Y) :=
  prod.lift (Pi.lift (fun d=>Pi.π (fun t=>X t ⨯ Y t) d ≫ prod.fst))
    (Pi.lift (fun d=>Pi.π (fun t=>X t ⨯ Y t) d ≫ prod.snd))

def pairingInv : (∏ᶜ X) ⨯ (∏ᶜ Y) ⟶ ∏ᶜ (fun d=>X d ⨯ Y d) :=
  Pi.lift (fun d=>prod.lift (prod.fst ≫ Pi.π X d) (prod.snd ≫ Pi.π Y d))

def pairingIso : (∏ᶜ fun d=>X d ⨯ Y d) ≅ (∏ᶜ X) ⨯ (∏ᶜ Y) where
  hom := pairingHom D X Y
  inv := pairingInv D X Y
  hom_inv_id := by
    apply Pi.hom_ext
    intro d
    apply prod.hom_ext
    · simp only [pairingHom,pairingInv,Category.assoc,Pi.lift_π_assoc,
        prod.lift_fst,prod.lift_fst_assoc,Pi.lift_π,Category.id_comp]
    · simp only [pairingHom,pairingInv,Category.assoc,Pi.lift_π_assoc,
        prod.lift_snd,prod.lift_snd_assoc,Pi.lift_π,Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · apply Pi.hom_ext
      intro d
      simp only [pairingHom,pairingInv,Category.assoc,prod.lift_fst_assoc,
        Pi.lift_π,Pi.lift_π_assoc,prod.lift_fst,Category.id_comp]
    · apply Pi.hom_ext
      intro d
      simp only [pairingHom,pairingInv,Category.assoc,prod.lift_snd_assoc,
        Pi.lift_π,Pi.lift_π_assoc,prod.lift_snd,Category.id_comp]

theorem pairingIso_first (d : D) :
    (pairingIso D X Y).hom ≫ prod.fst ≫ Pi.π X d=
      Pi.π (fun t=>X t ⨯ Y t) d ≫ prod.fst := by
  simp only [pairingIso,pairingHom,prod.lift_fst_assoc,Pi.lift_π]

theorem pairingIso_second (d : D) :
    (pairingIso D X Y).hom ≫ prod.snd ≫ Pi.π Y d=
      Pi.π (fun t=>X t ⨯ Y t) d ≫ prod.snd := by
  simp only [pairingIso,pairingHom,prod.lift_snd_assoc,Pi.lift_π]

end Feit.FiniteProductCoordinatesR8
