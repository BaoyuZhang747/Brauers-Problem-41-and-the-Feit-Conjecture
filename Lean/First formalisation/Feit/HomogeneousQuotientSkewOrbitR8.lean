import Feit.HomogeneousQuotientSkewWordR8
import Feit.HomogeneousQuotientDiagonalOrbitR8
import Feit.HomogeneousQuotientIntersectionMapR8

/-! The orbit side of the actual varying-radical skew diagram. Each
noninitial full intersection is the SAME subgroup with itself, and its
quotient orbit is its diagonal. The product of these actual intersection
quotients splits as the initial intersection quotient times the tail. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSkewOrbitR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientOrbitR8
open HomogeneousQuotientSkewWordR8
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))))
variable (J0 : Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G) (j0 : J0 ⟶ G)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj0 : IsClosedImmersion j0.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)

include hi hj0 in
theorem targetClosed (d : Fin (r+1)) :
    IsClosedImmersion (targetInclusion k r G H J0 i j0 d).hom.hom.left :=
  Fin.cases hj0 (fun a=>hi a.succ) d

def factorQuotient (d : Fin (r+1)) :
    QuotientData k G (pullback (i d) (targetInclusion k r G H J0 i j0 d))
      (pullback.fst (i d) (targetInclusion k r G H J0 i j0 d) ≫ i d) :=
  intersectionQuotient k (i d) (targetInclusion k r G H J0 i j0 d) (hi d)
    (targetClosed k r G H J0 i j0 hi hj0 d) hft hqc haff hQuotient

local notation "Tq" => factorQuotient k r G H J0 i j0 hi hj0 hft hqc haff hQuotient
local notation "tailQ" => (fun d : Fin r=>QuotientData.quotient (Q (Fin.succ d)))

def tailIso (d : Fin r) : (Tq d.succ).quotient ≅ (Q d.succ).quotient :=
  HomogeneousQuotientDiagonalOrbitR8.orbitIso k (i d.succ) (hi d.succ)
    hft hqc haff hQuotient (Q d.succ)

theorem tail_first (d : Fin r) :
    HomogeneousQuotientIntersectionMapR8.first k (i d.succ)
      (targetInclusion k r G H J0 i j0 d.succ) (Q d.succ) (Tq d.succ)=
      (tailIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q d).hom := by
  have h := congrArg (fun f=>f ≫ prod.fst)
    (HomogeneousQuotientDiagonalOrbitR8.canonicalOrbit_diagonal k (i d.succ) (hi d.succ)
      hft hqc haff hQuotient (Q d.succ))
  rw [HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq] at h
  simp only [HomogeneousQuotientIntersectionMapR8.orbit,Category.assoc,prod.lift_fst,Category.comp_id] at h
  exact h

theorem tail_second (d : Fin r) :
    HomogeneousQuotientIntersectionMapR8.second k (i d.succ)
      (targetInclusion k r G H J0 i j0 d.succ) (Q d.succ) (Tq d.succ)=
      (tailIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q d).hom := by
  have h := congrArg (fun f=>f ≫ prod.snd)
    (HomogeneousQuotientDiagonalOrbitR8.canonicalOrbit_diagonal k (i d.succ) (hi d.succ)
      hft hqc haff hQuotient (Q d.succ))
  rw [HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq] at h
  simp only [HomogeneousQuotientIntersectionMapR8.orbit,Category.assoc,prod.lift_snd,Category.comp_id] at h
  exact h

def splitHom : (∏ᶜ fun d=>(Tq d).quotient) ⟶ (Tq 0).quotient ⨯ (∏ᶜ tailQ) :=
  prod.lift (Pi.π (fun d=>(Tq d).quotient) 0)
    (Pi.lift (fun d=>Pi.π (fun d=>(Tq d).quotient) d.succ ≫
      (tailIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q d).hom))

def splitInv : (Tq 0).quotient ⨯ (∏ᶜ tailQ) ⟶ ∏ᶜ (fun d=>(Tq d).quotient) :=
  Pi.lift (fun d=>Fin.cases prod.fst (fun a=>prod.snd ≫ Pi.π tailQ a ≫
    (tailIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q a).inv) d)

def splitIso : (∏ᶜ fun d=>(Tq d).quotient) ≅ (Tq 0).quotient ⨯ (∏ᶜ tailQ) where
  hom := splitHom k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q
  inv := splitInv k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q
  hom_inv_id := by
    apply Pi.hom_ext
    intro d
    refine Fin.cases ?_ (fun a=>?_) d
    · simp only [splitHom,splitInv,Category.assoc,Pi.lift_π,Fin.cases_zero,
        prod.lift_fst,Category.id_comp]
    · simp only [splitHom,splitInv,Category.assoc,Pi.lift_π,Fin.cases_succ,
        prod.lift_snd_assoc,Pi.lift_π_assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · simp only [splitHom,splitInv,Category.assoc,prod.lift_fst,Pi.lift_π,
        Fin.cases_zero,Category.id_comp]
    · apply Pi.hom_ext
      intro d
      simp only [splitHom,splitInv,Category.assoc,prod.lift_snd_assoc,Pi.lift_π,
        Pi.lift_π_assoc,Fin.cases_succ,Iso.inv_hom_id,Category.comp_id,Category.id_comp]

theorem splitIso_first :
    (splitIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q).hom ≫ prod.fst=
      Pi.π (fun d=>(Tq d).quotient) 0 := prod.lift_fst _ _

theorem splitIso_tail (d : Fin r) :
    (splitIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q).hom ≫ prod.snd ≫ Pi.π tailQ d=
      Pi.π (fun d=>(Tq d).quotient) d.succ ≫
        (tailIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q d).hom := by
  simp only [splitIso,splitHom,prod.lift_snd_assoc,Pi.lift_π]

end Feit.HomogeneousQuotientSkewOrbitR8
