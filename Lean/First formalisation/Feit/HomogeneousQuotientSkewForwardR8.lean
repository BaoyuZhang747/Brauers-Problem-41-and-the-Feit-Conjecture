import Feit.HomogeneousQuotientSkewWordR8
import Feit.HomogeneousLangFiberR8

/-! The successive quotient composite is the actual Frobenius quotient
map when the literal upper word satisfies psi^(r+1)=F then sigma.
This proves the last comparison required by the skew coordinate reduction;
it never inverts psi or supplies a quotient comparison hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSkewForwardR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
open HomogeneousQuotientSkewWordR8 SuccessiveQuotientGraphsR8
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))))
variable (J0 : Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G) (j0 : J0 ⟶ G)
variable (sigma : Aut G) (psi : End G)
variable (s0 : H (Fin.last r) ⟶ J0) (ss : ∀d : Fin r,H d.castSucc ⟶ H d.succ)
variable (h0 : i (Fin.last r) ≫ (psi ≫ sigma.inv)=s0 ≫ j0)
variable (hs : ∀d : Fin r,i d.castSucc ≫ psi=ss d ≫ i d.succ)
variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)
local notation "Xi" => (fun d=>QuotientData.quotient (Q d))
local notation "Step" => quotientStep k r G H i psi ss hs Q
local notation "Wrap" => quotientWrap k r G H J0 i j0 sigma psi s0 h0 Q R0

theorem forward_square (d : Fin (r+1)) :
    (Q 0).quotientMap ≫ forward r Xi Step d =
      (psi^d.val : End G).hom.hom ≫ (Q d).quotientMap := by
  induction d using Fin.induction with
  | zero =>
    change (Q 0).quotientMap ≫ 𝟙 _=𝟙 _ ≫ (Q 0).quotientMap
    rw [Category.comp_id,Category.id_comp]
  | succ d ih =>
    rw [forward_succ,←Category.assoc,ih,Category.assoc,quotientStep,inducedMap_fac,
      ←Category.assoc]
    have hw : (psi^d.castSucc.val : End G).hom.hom ≫ psi.hom.hom =
        (psi^d.succ.val : End G).hom.hom := by
      change ((psi^d.castSucc.val : End G) ≫ psi).hom.hom = _
      simp only [Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def]
    rw [hw]

variable (F : End G) (sF : H 0 ⟶ J0) (hF : i 0 ≫ F=sF ≫ j0)
variable (hpower : (psi^(r+1) : End G)=F ≫ sigma.hom)

include hpower in
theorem wrapped_eq :
    forward r Xi Step (Fin.last r) ≫ Wrap=inducedMap k (Q 0) R0 F sF hF := by
  apply HomogeneousQuotientDescentR8.hom_ext k (Q 0)
  rw [←Category.assoc,forward_square,Category.assoc,quotientWrap,inducedMap_fac,
    ←Category.assoc,inducedMap_fac]
  have hw : (psi^r : End G) ≫ (psi ≫ sigma.inv)=F := by
    have hp : (psi^r : End G) ≫ psi=(psi^(r+1) : End G) := by
      simp only [pow_succ',End.mul_def]
    rw [←Category.assoc,hp,hpower,Category.assoc,sigma.hom_inv_id,Category.comp_id]
  have hm : (psi^r : End G).hom.hom ≫ (psi ≫ sigma.inv).hom.hom=F.hom.hom :=
    congrArg (fun f : G ⟶ G=>f.hom.hom) hw
  exact congrArg (fun f=>f ≫ R0.quotientMap) hm

include hpower in
theorem firstCondition_eq_graphMap :
    SkewQuotientGraphReductionR8.firstCondition r Xi Step Wrap =
      HomogeneousLangFiberR8.graphMap k (Q 0) R0 F sF hF := by
  unfold SkewQuotientGraphReductionR8.firstCondition HomogeneousLangFiberR8.graphMap
  rw [wrapped_eq k r G H J0 i j0 sigma psi s0 ss h0 hs Q R0 F sF hF hpower]

end Feit.HomogeneousQuotientSkewForwardR8
