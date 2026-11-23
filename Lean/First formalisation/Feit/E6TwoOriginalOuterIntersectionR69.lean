import Feit.E6TwoOriginalCOMP4IntersectionR69
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.FinCases

/-!
The single new structural input is the index of the SAME normal double cover
inside its published extension. Actual model, joint chart and COMP3 selection
applications remain explicit. The selected outside elements, intersection and
literal product decomposition below are deductions, not reference inputs.
-/
noncomputable section
namespace Feit.E6TwoOriginalOuterIntersectionR69

open E6TwoOriginalCOMP4HalfPowersR69
open E6TwoOriginalCOMP4IntersectionR69

/-- Closed certificate for all positive cover-class labels in the fixed table. -/
private theorem coverFusion_bound :
    ∀ i : Fin 202, coverFusion (i.val + 1) ≤ 174 := by
  intro i
  fin_cases i <;> decide

private theorem cyclic_member_square_of_index_two
    {A : Type*} [Group A] (T : Subgroup A) [T.Normal]
    (hIndex : T.index = 2) (x : A) (hx : x ∉ T)
    {y : A} (hyX : y ∈ Subgroup.zpowers x) (hyT : y ∈ T) :
    y ∈ Subgroup.zpowers (x ^ 2) := by
  let q : A →* A ⧸ T := QuotientGroup.mk' T
  have hSquare : x ^ 2 ∈ T := Subgroup.sq_mem_of_index_two hIndex x
  have hqSquare : q x ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (x ^ 2)).mpr hSquare
  have hqNe : q x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hqOrder : orderOf (q x) = 2 := orderOf_eq_prime hqSquare hqNe
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyX
  have hqPower : (q x) ^ k = 1 := by
    rw [← map_zpow, hk]
    exact (QuotientGroup.eq_one_iff y).mpr hyT
  have hDiv : (2 : ℤ) ∣ k := by
    simpa only [hqOrder, Nat.cast_ofNat] using (orderOf_dvd_iff_zpow_eq_one.mpr hqPower)
  obtain ⟨l, hl⟩ := hDiv
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨l, ?_⟩
  calc
    (x ^ 2) ^ l = x ^ ((2 : ℤ) * l) := by rw [zpow_mul, zpow_ofNat]
    _ = y := by rw [← hl]; exact hk

private theorem outer_configuration
    {A : Type*} [Group A] (T : Subgroup A) [T.Normal]
    (hIndex : T.index = 2) (z : A) (hzT : z ∈ T) (x : A) (hx : x ∉ T)
    (eH : (Subgroup.zpowers z × Subgroup.zpowers x) ≃*
      ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers x))
    (heH : ∀ u : Subgroup.zpowers z, ∀ v : Subgroup.zpowers x,
      ((eH (u, v) : ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers x)) : A) =
        (u : A) * (v : A)) :
    x ^ 2 ∈ T ∧
    (Subgroup.zpowers z ⊔ Subgroup.zpowers x) ⊓ T =
      Subgroup.zpowers z ⊔ Subgroup.zpowers (x ^ 2) ∧
    (∀ a : A, ∃ h : ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers x),
      ∃ u : T, (h : A) * (u : A) = a) ∧
    (Subgroup.zpowers z ⊔ Subgroup.zpowers x) ⊔ T = ⊤ := by
  let Z := Subgroup.zpowers z
  let X := Subgroup.zpowers x
  let X2 := Subgroup.zpowers (x ^ 2)
  let H := Z ⊔ X
  let M := Z ⊔ X2
  have hSquare : x ^ 2 ∈ T := Subgroup.sq_mem_of_index_two hIndex x
  have hZT : Z ≤ T := Subgroup.zpowers_le.mpr hzT
  have hX2T : X2 ≤ T := Subgroup.zpowers_le.mpr hSquare
  have hX2X : X2 ≤ X := Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x 2)
  have hIntersection : H ⊓ T = M := by
    apply le_antisymm
    · intro y hy
      obtain ⟨⟨u, v⟩, huv⟩ := eH.surjective ⟨y, hy.1⟩
      have hProduct : (u : A) * (v : A) = y :=
        (heH u v).symm.trans (congrArg (fun a : H => (a : A)) huv)
      have huT : (u : A) ∈ T := hZT u.property
      have huvT : (u : A) * (v : A) ∈ T := hProduct.symm ▸ hy.2
      have hvT : (v : A) ∈ T := (T.mul_mem_cancel_left huT).mp huvT
      have hvSquare : (v : A) ∈ X2 :=
        cyclic_member_square_of_index_two T hIndex x hx v.property hvT
      rw [← hProduct]
      exact M.mul_mem ((show Z ≤ M from le_sup_left) u.property)
        ((show X2 ≤ M from le_sup_right) hvSquare)
    · exact le_inf (sup_le le_sup_left (hX2X.trans le_sup_right)) (sup_le hZT hX2T)
  have hProduct : ∀ a : A, ∃ h : H, ∃ u : T, (h : A) * (u : A) = a := by
    intro a
    by_cases ha : a ∈ T
    · exact ⟨1, ⟨a, ha⟩, one_mul a⟩
    · have hxInv : x⁻¹ ∉ T := by
        intro h
        exact hx (by simpa only [inv_inv] using T.inv_mem h)
      have hRest : x⁻¹ * a ∈ T :=
        (Subgroup.mul_mem_iff_of_index_two hIndex).mpr
          ⟨fun h => (hxInv h).elim, fun h => (ha h).elim⟩
      refine ⟨⟨x, (show X ≤ H from le_sup_right) (Subgroup.mem_zpowers x)⟩,
        ⟨x⁻¹ * a, hRest⟩, ?_⟩
      exact mul_inv_cancel_left x a
  have hSup : H ⊔ T = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨h, u, rfl⟩ := hProduct a
    exact (H ⊔ T).mul_mem ((show H ≤ H ⊔ T from le_sup_left) h.property)
      ((show T ≤ H ⊔ T from le_sup_right) u.property)
  exact ⟨hSquare, hIntersection, hProduct, hSup⟩

/-- The SAME selected class representatives and multiplication equivalences
give the original H-intersection-T and H-times-T configuration. Index two is
the sole new published structural input; model and COMP3 applicability remain.
-/
theorem original_selected_outer_configuration
    {B : Type} [Group B] [Finite B]
    (t : B) (ht : orderOf t = 2)
    (T : Subgroup (Subgroup.centralizer ({t} : Set B))) [T.Normal]
    (extensionChart : ConjClasses (Subgroup.centralizer ({t} : Set B)) ≃ Fin 320)
    (coverChart : ConjClasses T ≃ Fin 202)
    (z : Subgroup.center T) (hz : orderOf (z : T) = 2)
    (hzClass : classLabel coverChart (z : T) = 2)
    (hFusion : ∀ y : T,
      classLabel extensionChart (y : Subgroup.centralizer ({t} : Set B)) =
        coverFusion (classLabel coverChart y))
    (hPowerTwo : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 2) = extensionPowerTwo (classLabel extensionChart y))
    (hPowerSeven : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 7) = extensionPowerSeven (classLabel extensionChart y))
    (hPowerSeventeen : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 17) = extensionPowerSeventeen (classLabel extensionChart y))
    (x : Fin 3 → Subgroup.centralizer ({t} : Set B))
    (hClassZero : classLabel extensionChart (x 0) = 175)
    (hClassOne : classLabel extensionChart (x 1) = 291)
    (hClassTwo : classLabel extensionChart (x 2) = 303)
    (hOrderZero : orderOf (x 0) = 2)
    (hOrderOne : orderOf (x 1) = 28)
    (hOrderTwo : orderOf (x 2) = 34)
    {S : Type} [Group S]
    (piCover : T →* S) (hOnto : Function.Surjective piCover)
    (hCentreless : Subgroup.center S = ⊥)
    (hCentralKernel : piCover.ker ≤ Subgroup.center T)
    (hKernelTwo : Nat.card piCover.ker = 2)
    (hIndex : T.index = 2) :
    Subgroup.center T = Subgroup.zpowers (z : T) ∧
    ((z : T) : Subgroup.centralizer ({t} : Set B)) ∈
      Subgroup.center (Subgroup.centralizer ({t} : Set B)) ∧
    ∀ j : Fin 3,
      let Z := Subgroup.zpowers ((z : T) : Subgroup.centralizer ({t} : Set B))
      let X := Subgroup.zpowers (x j)
      let X2 := Subgroup.zpowers ((x j) ^ 2)
      Disjoint X Z ∧ Disjoint X2 Z ∧ (Z ⊔ X2 ≤ Z ⊔ X) ∧
      ∃ eH : (Z × X) ≃* ↥(Z ⊔ X), ∃ eM : (Z × X2) ≃* ↥(Z ⊔ X2),
        (∀ u : Z, ∀ v : X,
          ((eH (u, v) : ↥(Z ⊔ X)) : Subgroup.centralizer ({t} : Set B)) =
            (u : Subgroup.centralizer ({t} : Set B)) * v) ∧
        (∀ u : Z, ∀ v : X2,
          ((eM (u, v) : ↥(Z ⊔ X2)) : Subgroup.centralizer ({t} : Set B)) =
            (u : Subgroup.centralizer ({t} : Set B)) * v) ∧
        x j ∉ T ∧ (x j) ^ 2 ∈ T ∧
        (Z ⊔ X) ⊓ T = Z ⊔ X2 ∧
        (∀ a : Subgroup.centralizer ({t} : Set B),
          ∃ h : ↥(Z ⊔ X), ∃ u : T,
            (h : Subgroup.centralizer ({t} : Set B)) *
              (u : Subgroup.centralizer ({t} : Set B)) = a) ∧
        (Z ⊔ X) ⊔ T = ⊤ := by
  have hParent := original_selected_intersections_and_products t ht T
    extensionChart coverChart z hz hzClass hFusion hPowerTwo hPowerSeven hPowerSeventeen
    x hClassZero hClassOne hClassTwo hOrderZero hOrderOne hOrderTwo
    piCover hOnto hCentreless hCentralKernel hKernelTwo
  have hCoverBound : ∀ y : T, coverFusion (classLabel coverChart y) ≤ 174 := by
    intro y
    exact coverFusion_bound (coverChart (ConjClasses.mk y))
  have hClassBound : ∀ j : Fin 3, 174 < classLabel extensionChart (x j) := by
    have h0 : 174 < classLabel extensionChart (x 0) := by rw [hClassZero]; decide
    have h1 : 174 < classLabel extensionChart (x 1) := by rw [hClassOne]; decide
    have h2 : 174 < classLabel extensionChart (x 2) := by rw [hClassTwo]; decide
    exact Fin.cases h0 (fun i => Fin.cases h1 (fun k =>
      Fin.cases h2 (fun i => Fin.elim0 i) k) i)
  have hOutside : ∀ j : Fin 3, x j ∉ T := by
    intro j hj
    have hBound := hCoverBound ⟨x j, hj⟩
    rw [← hFusion] at hBound
    exact (Nat.not_le_of_lt (hClassBound j)) hBound
  refine ⟨hParent.1, hParent.2.1, ?_⟩
  intro j
  dsimp only
  obtain ⟨hDisjoint, hDisjointSquare, hInclusion, eH, eM, heH, heM⟩ := hParent.2.2 j
  have hConfiguration := outer_configuration T hIndex
    ((z : T) : Subgroup.centralizer ({t} : Set B)) (z : T).property
    (x j) (hOutside j) eH heH
  exact ⟨hDisjoint, hDisjointSquare, hInclusion, eH, eM, heH, heM,
    hOutside j, hConfiguration.1, hConfiguration.2.1,
    hConfiguration.2.2.1, hConfiguration.2.2.2⟩

end Feit.E6TwoOriginalOuterIntersectionR69
