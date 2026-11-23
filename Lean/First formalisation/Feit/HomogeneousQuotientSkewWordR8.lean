import Feit.HomogeneousQuotientProductNaturalityR8
import Feit.SkewGroupSchemeFixedR8
import Feit.SkewQuotientCoordinateDiagramR8

/-! The actual skew group endomorphism descends to the literal varying
quotient graph. Its target radicals are J0 in the initial coordinate and
the SAME H_i thereafter. No forward subgroup map or Frobenius is inverted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSkewWordR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientProductNaturalityR8 HomogeneousQuotientDescentR8
variable (k : Type) [Field k] (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))))
variable (J0 : Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G) (j0 : J0 ⟶ G)
variable (sigma : Aut G) (psi : End G)

def targetGroup : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))) :=
  Fin.cases J0 (fun d=>H d.succ)

def targetInclusion : ∀d,targetGroup k r H J0 d ⟶ G :=
  Fin.cases j0 (fun d=>i d.succ)

def predecessor : Fin (r+1) → Fin (r+1) := Fin.cases (Fin.last r) (fun d=>d.castSucc)

def ambientStep : ∀d : Fin (r+1),G ⟶ G :=
  Fin.cases (psi ≫ sigma.inv) (fun _=>psi)

theorem groupMap_eq_skew :
    groupMap k (Fin (r+1)) (fun _=>G) (fun _=>G) (predecessor r)
      (ambientStep k r G sigma psi)=SkewGroupSchemeFixedR8.skewEnd G sigma psi (r+1) := by
  apply Pi.hom_ext
  intro d
  refine Fin.cases ?_ (fun a=>?_) d
  · simp only [groupMap_projection,predecessor,ambientStep,Fin.cases_zero,
      SkewGroupSchemeFixedR8.skew_zero,Category.assoc]
  · simp only [groupMap_projection,predecessor,ambientStep,Fin.cases_succ,
      SkewGroupSchemeFixedR8.skew_succ]

variable (s0 : H (Fin.last r) ⟶ J0) (ss : ∀d : Fin r,H d.castSucc ⟶ H d.succ)
variable (h0 : i (Fin.last r) ≫ (psi ≫ sigma.inv)=s0 ≫ j0)
variable (hs : ∀d : Fin r,i d.castSucc ≫ psi=ss d ≫ i d.succ)

def subgroupStep : ∀d,H (predecessor r d) ⟶ targetGroup k r H J0 d :=
  Fin.cases s0 (fun d=>ss d)

include h0 hs in
theorem step_square (d : Fin (r+1)) :
    i (predecessor r d) ≫ ambientStep k r G sigma psi d=
      subgroupStep k r H J0 s0 ss d ≫ targetInclusion k r G H J0 i j0 d := by
  refine Fin.cases ?_ (fun a=>?_) d
  · exact h0
  · exact hs a

variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)

def targetQuotient : ∀d,QuotientData k G (targetGroup k r H J0 d)
    (targetInclusion k r G H J0 i j0 d) :=
  Fin.cases R0 (fun d=>Q d.succ)

def quotientStep (d : Fin r) : (Q d.castSucc).quotient ⟶ (Q d.succ).quotient :=
  inducedMap k (Q d.castSucc) (Q d.succ) psi (ss d) (hs d)

def quotientWrap : (Q (Fin.last r)).quotient ⟶ R0.quotient :=
  inducedMap k (Q (Fin.last r)) R0 (psi ≫ sigma.inv) s0 h0

def targetSplit :
    (∏ᶜ fun d=>(targetQuotient k r G H J0 i j0 Q R0 d).quotient) ≅
      R0.quotient ⨯ (∏ᶜ fun d : Fin r=>(Q d.succ).quotient) :=
  FiniteProductCoordinatesR8.splitIso r
    (fun d=>(targetQuotient k r G H J0 i j0 Q R0 d).quotient)

theorem coordinate_skew :
    coordinateMap k (Fin (r+1)) (fun _=>G) H (fun _=>G) (targetGroup k r H J0)
      i (targetInclusion k r G H J0 i j0) (predecessor r) (ambientStep k r G sigma psi)
      (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs)
      Q (targetQuotient k r G H J0 i j0 Q R0) ≫ (targetSplit k r G H J0 i j0 Q R0).hom =
    SkewQuotientCoordinateDiagramR8.skewMap r (fun d=>(Q d).quotient)
      (quotientStep k r G H i psi ss hs Q)
      (quotientWrap k r G H J0 i j0 sigma psi s0 h0 Q R0) := by
  apply prod.hom_ext
  · rw [Category.assoc]
    change _ ≫ ((FiniteProductCoordinatesR8.splitIso r
      (fun d=>(targetQuotient k r G H J0 i j0 Q R0 d).quotient)).hom ≫ prod.fst)=_
    rw [FiniteProductCoordinatesR8.splitIso_first,coordinateMap_projection]
    simp only [SkewQuotientCoordinateDiagramR8.skewMap,prod.lift_fst]
    rfl
  · apply Pi.hom_ext
    intro d
    rw [Category.assoc,Category.assoc]
    change _ ≫ ((FiniteProductCoordinatesR8.splitIso r
      (fun d=>(targetQuotient k r G H J0 i j0 Q R0 d).quotient)).hom ≫ prod.snd ≫
        Pi.π (fun t : Fin r=>(targetQuotient k r G H J0 i j0 Q R0 t.succ).quotient) d)=_
    rw [FiniteProductCoordinatesR8.splitIso_tail,coordinateMap_projection]
    simp only [SkewQuotientCoordinateDiagramR8.skewMap,prod.lift_snd,
      SuccessiveQuotientGraphsR8.stepped,Pi.lift_π]
    rfl

end Feit.HomogeneousQuotientSkewWordR8
