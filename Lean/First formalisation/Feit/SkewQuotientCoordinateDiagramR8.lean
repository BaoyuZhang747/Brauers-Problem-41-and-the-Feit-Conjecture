import Feit.FiniteProductCoordinatesR8
import Feit.SkewQuotientGraphReductionR8

/-! Literal coordinate regrouping of the product quotient diagram. The
left orbit is the original first orbit and actual diagonal tail; the
right map is the skew forward quotient map. Regrouping gives the checked
successive-graph pullback, without an inverse of any Frobenius map. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.SkewQuotientCoordinateDiagramR8
open SuccessiveQuotientGraphsR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [HasPullbacks C] [HasEqualizers C]

def shuffleHom (A B D E : C) : (A ⨯ B) ⨯ (D ⨯ E) ⟶ (A ⨯ D) ⨯ (B ⨯ E) :=
  prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.snd ≫ prod.fst))
    (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ prod.snd))

def shuffleIso (A B D E : C) : (A ⨯ B) ⨯ (D ⨯ E) ≅ (A ⨯ D) ⨯ (B ⨯ E) where
  hom := shuffleHom A B D E
  inv := shuffleHom A D B E
  hom_inv_id := by
    apply prod.hom_ext
    · apply prod.hom_ext <;>
        simp only [shuffleHom,Category.assoc,prod.lift_fst_assoc,prod.lift_snd_assoc,
          prod.lift_fst,prod.lift_snd,Category.id_comp]
    · apply prod.hom_ext <;>
        simp only [shuffleHom,Category.assoc,prod.lift_fst_assoc,prod.lift_snd_assoc,
          prod.lift_fst,prod.lift_snd,Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · apply prod.hom_ext <;>
        simp only [shuffleHom,Category.assoc,prod.lift_fst_assoc,prod.lift_snd_assoc,
          prod.lift_fst,prod.lift_snd,Category.id_comp]
    · apply prod.hom_ext <;>
        simp only [shuffleHom,Category.assoc,prod.lift_fst_assoc,prod.lift_snd_assoc,
          prod.lift_fst,prod.lift_snd,Category.id_comp]

variable (r : ℕ) (X : Fin (r+1) → C) {A Y : C}
variable (step : ∀i : Fin r,X i.castSucc ⟶ X i.succ)
variable (wrap : X (Fin.last r) ⟶ Y) (orbit : A ⟶ X 0 ⨯ Y)

abbrev tail := ∏ᶜ (fun i : Fin r=>X i.succ)

def reorderIso : (∏ᶜ X) ⨯ (Y ⨯ tail r X) ≅ (X 0 ⨯ Y) ⨯ (tail r X ⨯ tail r X) :=
  prod.mapIso (FiniteProductCoordinatesR8.splitIso r X) (Iso.refl _) ≪≫
    shuffleIso (X 0) (tail r X) Y (tail r X)

def productOrbit : A ⨯ tail r X ⟶ (∏ᶜ X) ⨯ (Y ⨯ tail r X) :=
  prod.lift
    (prod.lift (prod.fst ≫ orbit ≫ prod.fst) prod.snd ≫
      (FiniteProductCoordinatesR8.splitIso r X).inv)
    (prod.lift (prod.fst ≫ orbit ≫ prod.snd) prod.snd)

def skewMap : (∏ᶜ X) ⟶ Y ⨯ tail r X :=
  prod.lift (Pi.π X (Fin.last r) ≫ wrap) (stepped r X step)

def quotientGraph : (∏ᶜ X) ⟶ (∏ᶜ X) ⨯ (Y ⨯ tail r X) :=
  prod.lift (𝟙 _) (skewMap r X step wrap)

theorem productOrbit_reorder :
    productOrbit r X orbit ≫ (reorderIso r X (Y:=Y)).hom=
      PullbackProductDiagonalR8.orbitMap orbit := by
  apply prod.hom_ext
  · apply prod.hom_ext <;>
      simp only [productOrbit,reorderIso,Iso.trans_hom,prod.mapIso_hom,shuffleIso,
        shuffleHom,Category.assoc,prod.map_fst_assoc,prod.map_snd_assoc,
        prod.lift_fst_assoc,prod.lift_snd_assoc,prod.lift_fst,prod.lift_snd,
        Iso.inv_hom_id_assoc,Iso.refl_hom,Category.comp_id,Category.id_comp,PullbackProductDiagonalR8.orbitMap]
  · apply prod.hom_ext <;>
      simp only [productOrbit,reorderIso,Iso.trans_hom,prod.mapIso_hom,shuffleIso,
        shuffleHom,Category.assoc,prod.map_fst_assoc,prod.map_snd_assoc,
        prod.lift_fst_assoc,prod.lift_snd_assoc,prod.lift_fst,prod.lift_snd,
        Iso.inv_hom_id_assoc,Iso.refl_hom,Category.comp_id,Category.id_comp,PullbackProductDiagonalR8.orbitMap]

theorem quotientGraph_reorder :
    quotientGraph r X step wrap ≫ (reorderIso r X (Y:=Y)).hom=
      PullbackProductDiagonalR8.conditionMap (SkewQuotientGraphReductionR8.headCondition r X wrap)
        (later r X) (stepped r X step) := by
  apply prod.hom_ext
  · apply prod.hom_ext <;>
      simp only [quotientGraph,skewMap,reorderIso,Iso.trans_hom,prod.mapIso_hom,shuffleIso,
        shuffleHom,Category.assoc,prod.map_fst_assoc,prod.map_snd_assoc,
        prod.lift_fst_assoc,prod.lift_snd_assoc,prod.lift_fst,prod.lift_snd,
        Iso.refl_hom,Category.comp_id,Category.id_comp,PullbackProductDiagonalR8.conditionMap,
        SkewQuotientGraphReductionR8.headCondition,FiniteProductCoordinatesR8.splitIso,
        FiniteProductCoordinatesR8.splitHom,later]
  · apply prod.hom_ext <;>
      simp only [quotientGraph,skewMap,reorderIso,Iso.trans_hom,prod.mapIso_hom,shuffleIso,
        shuffleHom,Category.assoc,prod.map_fst_assoc,prod.map_snd_assoc,
        prod.lift_fst_assoc,prod.lift_snd_assoc,prod.lift_fst,prod.lift_snd,
        Iso.refl_hom,Category.comp_id,Category.id_comp,PullbackProductDiagonalR8.conditionMap,
        SkewQuotientGraphReductionR8.headCondition,FiniteProductCoordinatesR8.splitIso,
        FiniteProductCoordinatesR8.splitHom,later]

def coordinateIso :
    pullback (productOrbit r X orbit) (quotientGraph r X step wrap) ≅
      PullbackProductDiagonalR8.whole orbit (SkewQuotientGraphReductionR8.headCondition r X wrap)
        (later r X) (stepped r X step) :=
  asIso (pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (reorderIso r X (Y:=Y)).hom
    (by simpa only [Category.id_comp] using productOrbit_reorder r X orbit)
    (by simpa only [Category.id_comp] using quotientGraph_reorder r X step wrap))

def reductionIso :
    pullback (productOrbit r X orbit) (quotientGraph r X step wrap) ≅
      pullback orbit (SkewQuotientGraphReductionR8.firstCondition r X step wrap) :=
  coordinateIso r X step wrap orbit ≪≫ SkewQuotientGraphReductionR8.reductionIso r X step wrap orbit

theorem reductionIso_first :
    (reductionIso r X step wrap orbit).hom ≫
      pullback.fst orbit (SkewQuotientGraphReductionR8.firstCondition r X step wrap)=
      pullback.fst (productOrbit r X orbit) (quotientGraph r X step wrap) ≫ prod.fst := by
  simp only [reductionIso,Iso.trans_hom,Category.assoc,SkewQuotientGraphReductionR8.reductionIso_first]
  simp only [coordinateIso,asIso_hom,pullback.map,pullback.lift_fst_assoc,Category.comp_id]

theorem reductionIso_zero :
    (reductionIso r X step wrap orbit).hom ≫
      pullback.snd orbit (SkewQuotientGraphReductionR8.firstCondition r X step wrap)=
      pullback.snd (productOrbit r X orbit) (quotientGraph r X step wrap) ≫ Pi.π X 0 := by
  simp only [reductionIso,Iso.trans_hom,Category.assoc,SkewQuotientGraphReductionR8.reductionIso_zero]
  simp only [coordinateIso,asIso_hom,pullback.map,pullback.lift_snd_assoc,Category.comp_id]

end Feit.SkewQuotientCoordinateDiagramR8
