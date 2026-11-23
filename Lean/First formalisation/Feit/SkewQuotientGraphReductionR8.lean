import Feit.SuccessiveGraphOrbitReductionR8

/-! The wrapped first coordinate of the skew quotient diagram. Successive
forward quotient maps leave exactly the original first orbit condition;
the displayed inverse uses only their forward composite. The comparison
with actual radicals and their canonical quotient data is separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.SkewQuotientGraphReductionR8
open SuccessiveQuotientGraphsR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [HasPullbacks C] [HasEqualizers C]
variable (r : ℕ) (X : Fin (r+1) → C)
variable (step : ∀i : Fin r,X i.castSucc ⟶ X i.succ)
variable {A Y : C} (wrap : X (Fin.last r) ⟶ Y) (orbit : A ⟶ X 0 ⨯ Y)

def headCondition : (∏ᶜ X) ⟶ X 0 ⨯ Y :=
  prod.lift (Pi.π X 0) (Pi.π X (Fin.last r) ≫ wrap)

def firstCondition : X 0 ⟶ X 0 ⨯ Y :=
  prod.lift (𝟙 (X 0)) (forward r X step (Fin.last r) ≫ wrap)

theorem graph_headCondition :
    graph r X step ≫ headCondition r X wrap=firstCondition r X step wrap := by
  simp only [headCondition,firstCondition,prod.comp_lift,graph,Pi.lift_π,
    Pi.lift_π_assoc,forward_zero]

def headIso :
    pullback orbit (graph r X step ≫ headCondition r X wrap) ≅
    pullback orbit (firstCondition r X step wrap) :=
  asIso (pullback.map orbit (graph r X step ≫ headCondition r X wrap)
    orbit (firstCondition r X step wrap) (𝟙 A) (𝟙 (X 0)) (𝟙 (X 0 ⨯ Y))
    (by simp only [Category.comp_id,Category.id_comp])
    (by simp only [Category.comp_id,Category.id_comp,graph_headCondition]))

def reductionIso :
    PullbackProductDiagonalR8.whole orbit (headCondition r X wrap)
      (later r X) (stepped r X step) ≅
    pullback orbit (firstCondition r X step wrap) :=
  SuccessiveGraphOrbitReductionR8.locusIso r X step orbit (headCondition r X wrap) ≪≫
    headIso r X step wrap orbit

theorem reductionIso_first :
    (reductionIso r X step wrap orbit).hom ≫
      pullback.fst orbit (firstCondition r X step wrap)=
    pullback.fst (PullbackProductDiagonalR8.orbitMap orbit)
      (PullbackProductDiagonalR8.conditionMap (headCondition r X wrap) (later r X) (stepped r X step)) ≫
      prod.fst := by
  simp only [reductionIso,Iso.trans_hom,Category.assoc,headIso,asIso_hom,pullback.map,
    pullback.lift_fst,Category.comp_id]
  exact SuccessiveGraphOrbitReductionR8.locusIso_first r X step orbit (headCondition r X wrap)

theorem reductionIso_zero :
    (reductionIso r X step wrap orbit).hom ≫
      pullback.snd orbit (firstCondition r X step wrap)=
    pullback.snd (PullbackProductDiagonalR8.orbitMap orbit)
      (PullbackProductDiagonalR8.conditionMap (headCondition r X wrap) (later r X) (stepped r X step)) ≫
      Pi.π X 0 := by
  simp only [reductionIso,Iso.trans_hom,Category.assoc,headIso,asIso_hom,pullback.map,
    pullback.lift_snd,Category.comp_id]
  exact SuccessiveGraphOrbitReductionR8.locusIso_zero r X step orbit (headCondition r X wrap)

theorem reductionIso_inv_coordinates :
    (reductionIso r X step wrap orbit).inv ≫
      pullback.snd (PullbackProductDiagonalR8.orbitMap orbit)
        (PullbackProductDiagonalR8.conditionMap (headCondition r X wrap) (later r X) (stepped r X step)) =
      pullback.snd orbit (firstCondition r X step wrap) ≫ graph r X step := by
  simp only [reductionIso,Iso.trans_inv,Category.assoc,
    SuccessiveGraphOrbitReductionR8.locusIso_inv_coordinates]
  have hh : (headIso r X step wrap orbit).hom ≫
      pullback.snd orbit (firstCondition r X step wrap)=
      pullback.snd orbit (graph r X step ≫ headCondition r X wrap) := by
    simp only [headIso,asIso_hom,pullback.map,pullback.lift_snd,Category.comp_id]
  rw [←hh]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

end Feit.SkewQuotientGraphReductionR8
