import Feit.E6TwoOriginalCOMP4HalfPowersR69
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.Finite

/-!
The actual normal double-cover map has domain the same T inside the same
centralizer A. Its central kernel, order and centreless quotient are structural
reference inputs. The identification of this map with the printed original
cover remains an explicit application obligation; abstract groups alone do not
populate it. Centre generation, A-centrality, cyclic disjointness and the
literal multiplication maps below are deductions, not input outcomes.
-/
noncomputable section
namespace Feit.E6TwoOriginalCOMP4IntersectionR69

open E6TwoOriginalCOMP4HalfPowersR69

private theorem centre_from_double_cover
    {D S : Type*} [Group D] [Finite D] [Group S]
    (piCover : D →* S) (hOnto : Function.Surjective piCover)
    (hCentreless : Subgroup.center S = ⊥)
    (hCentralKernel : piCover.ker ≤ Subgroup.center D)
    (hKernelTwo : Nat.card piCover.ker = 2)
    (z : Subgroup.center D) (hz : orderOf (z : D) = 2) :
    Subgroup.center D = Subgroup.zpowers (z : D) ∧
      Nat.card (Subgroup.center D) = 2 := by
  classical
  letI : Fintype D := Fintype.ofFinite D
  have hCentreKernel : Subgroup.center D = piCover.ker := by
    apply le_antisymm
    · intro y hy
      have hImage : piCover y ∈ Subgroup.center S := by
        apply Subgroup.mem_center_iff.mpr
        intro s
        obtain ⟨d, rfl⟩ := hOnto s
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hy d]
      change piCover y = 1
      exact Subgroup.mem_bot.mp (hCentreless ▸ hImage)
    · exact hCentralKernel
  have hCardCentre : Nat.card (Subgroup.center D) = 2 := by
    rw [hCentreKernel]
    exact hKernelTwo
  have hPowerLe : Subgroup.zpowers (z : D) ≤ Subgroup.center D :=
    Subgroup.zpowers_le.mpr z.property
  have hCardPower : Nat.card (Subgroup.zpowers (z : D)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hz]
  have hEq : Subgroup.zpowers (z : D) = Subgroup.center D :=
    Subgroup.eq_of_le_of_card_ge hPowerLe (by rw [hCardCentre, hCardPower])
  exact ⟨hEq.symm, hCardCentre⟩

private theorem included_central_of_centre_two
    {A : Type*} [Group A] (T : Subgroup A) [T.Normal]
    (z : Subgroup.center T) (hz : orderOf (z : T) = 2)
    (hCentreTwo : Nat.card (Subgroup.center T) = 2) :
    ((z : T) : A) ∈ Subgroup.center A := by
  have hzNontrivial : (z : T) ≠ 1 := by
    intro h
    apply (by decide : (1 : ℕ) ≠ 2)
    simpa only [h, orderOf_one] using hz
  have hzNe : z ≠ 1 := fun h => hzNontrivial (congrArg Subtype.val h)
  obtain ⟨w, hw, hUnique⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center T)).mp hCentreTwo
  apply Subgroup.mem_center_iff.mpr
  intro a
  let e : Subgroup.center T ≃* Subgroup.center T :=
    Subgroup.centerCongr (MulAut.conjNormal (H := T) a)
  have heNe : e z ≠ 1 := e.map_ne_one_iff.mpr hzNe
  have hFixed : e z = z := (hUnique (e z) heNe).trans (hUnique z hzNe).symm
  have hConjugate := congrArg (fun y : Subgroup.center T => ((y : T) : A)) hFixed
  change a * ((z : T) : A) * a⁻¹ = ((z : T) : A) at hConjugate
  exact mul_inv_eq_iff_eq_mul.mp hConjugate

private theorem halfpower_excludes_cyclic_membership
    {A : Type*} [Group A] [Finite A] (x z : A)
    (hz : orderOf z = 2) (hx : orderOf x ≠ 0) (hEven : 2 ∣ orderOf x)
    (hHalf : x ^ (orderOf x / 2) ≠ z) : z ∉ Subgroup.zpowers x := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  intro hMember
  let C := Subgroup.zpowers x
  have hDiv : 2 ∣ Fintype.card C := by
    change 2 ∣ Fintype.card (Subgroup.zpowers x)
    rw [Fintype.card_zpowers]
    exact hEven
  have hCount : (Finset.univ.filter (fun y : C => orderOf y = 2)).card = 1 := by
    simpa only [show Nat.totient 2 = 1 from by decide] using
      (IsCyclic.card_orderOf_eq_totient (α := C) (d := 2) hDiv)
  obtain ⟨w, hw, hUnique⟩ :=
    (Fintype.existsUnique_iff_card_one (fun y : C => orderOf y = 2)).mpr hCount
  let zC : C := ⟨z, hMember⟩
  let halfC : C := ⟨x ^ (orderOf x / 2), Subgroup.npow_mem_zpowers x _⟩
  have hzC : orderOf zC = 2 :=
    (orderOf_injective C.subtype Subtype.val_injective zC).symm.trans hz
  have hHalfC : orderOf halfC = 2 :=
    (orderOf_injective C.subtype Subtype.val_injective halfC).symm.trans
      (orderOf_pow_orderOf_div hx hEven)
  have hEqual : zC = halfC := (hUnique zC hzC).trans (hUnique halfC hHalfC).symm
  exact hHalf (congrArg (fun y : C => (y : A)) hEqual).symm

private theorem disjoint_of_involution_not_mem
    {A : Type*} [Group A] [Finite A] (X : Subgroup A) (z : A)
    (hz : orderOf z = 2) (hNot : z ∉ X) : Disjoint X (Subgroup.zpowers z) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  have hzNe : z ≠ 1 := by
    intro h
    apply (by decide : (1 : ℕ) ≠ 2)
    simpa only [h, orderOf_one] using hz
  have hCard : Nat.card (Subgroup.zpowers z) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hz]
  obtain ⟨w, hw, hUnique⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.zpowers z)).mp hCard
  let zZ : Subgroup.zpowers z := ⟨z, Subgroup.mem_zpowers z⟩
  have hzZ : zZ ≠ 1 := fun h => hzNe (congrArg Subtype.val h)
  apply Subgroup.disjoint_def.mpr
  intro y hyX hyZ
  by_cases hyOne : y = 1
  · exact hyOne
  · let yZ : Subgroup.zpowers z := ⟨y, hyZ⟩
    have hyNe : yZ ≠ 1 := fun h => hyOne (congrArg Subtype.val h)
    have hyEq : yZ = zZ := (hUnique yZ hyNe).trans (hUnique zZ hzZ).symm
    have hyz : y = z := congrArg Subtype.val hyEq
    exact (hNot (hyz ▸ hyX)).elim

private theorem literal_multiplication_equiv
    {A : Type*} [Group A] (Z X : Subgroup A)
    (hCentral : Z ≤ Subgroup.center A) (hDisjoint : Disjoint Z X) :
    ∃ e : (Z × X) ≃* ↥(Z ⊔ X),
      ∀ u : Z, ∀ v : X, ((e (u, v) : ↥(Z ⊔ X)) : A) = (u : A) * (v : A) := by
  let f : (Z × X) →* A := {
    toFun := fun p => (p.1 : A) * (p.2 : A)
    map_one' := one_mul 1
    map_mul' := by
      intro a b
      change ((a.1 : A) * (b.1 : A)) * ((a.2 : A) * (b.2 : A)) =
        ((a.1 : A) * (a.2 : A)) * ((b.1 : A) * (b.2 : A))
      have hc := Subgroup.mem_center_iff.mp (hCentral b.1.property) (a.2 : A)
      simp only [mul_assoc]
      rw [← mul_assoc (b.1 : A) (a.2 : A) (b.2 : A), ← hc,
        mul_assoc (a.2 : A) (b.1 : A) (b.2 : A)] }
  have hMem : ∀ p : Z × X, f p ∈ Z ⊔ X := by
    intro p
    exact (Z ⊔ X).mul_mem
      ((show Z ≤ Z ⊔ X from le_sup_left) p.1.property)
      ((show X ≤ Z ⊔ X from le_sup_right) p.2.property)
  have hContains : Z ⊔ X ≤ f.range := by
    apply sup_le
    · intro z hz
      exact ⟨(⟨z, hz⟩, 1), mul_one z⟩
    · intro x hx
      exact ⟨(1, ⟨x, hx⟩), one_mul x⟩
  let fc : (Z × X) →* ↥(Z ⊔ X) := f.codRestrict (Z ⊔ X) hMem
  have hInjective : Function.Injective fc := by
    intro a b hab
    exact Subgroup.mul_injective_of_disjoint hDisjoint
      (congrArg (fun y : ↥(Z ⊔ X) => (y : A)) hab)
  have hSurjective : Function.Surjective fc := by
    intro y
    obtain ⟨p, hp⟩ := hContains y.property
    exact ⟨p, Subtype.ext hp⟩
  let e : (Z × X) ≃* ↥(Z ⊔ X) := MulEquiv.ofBijective fc ⟨hInjective, hSurjective⟩
  exact ⟨e, fun _ _ => rfl⟩

/-- The reference surface names the SAME actual central double cover of the
normal subgroup T. It does not supply any of the intersection/product outputs.
The precise printed-model interpretation and COMP3 selected-x producer are
retained application obligations; the conditional deduction uses one COMP4 call.
-/
theorem original_selected_intersections_and_products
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
    (hKernelTwo : Nat.card piCover.ker = 2) :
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
            (u : Subgroup.centralizer ({t} : Set B)) * v) := by
  have hCentre := centre_from_double_cover piCover hOnto hCentreless hCentralKernel hKernelTwo z hz
  have hCentral := included_central_of_centre_two T z hz hCentre.2
  have hHalf := original_selected_halfpowers_ne_central t ht T extensionChart coverChart z hz
    hzClass hFusion hPowerTwo hPowerSeven hPowerSeventeen x
    hClassZero hClassOne hClassTwo hOrderZero hOrderOne hOrderTwo
  have hzA : orderOf ((z : T) : Subgroup.centralizer ({t} : Set B)) = 2 :=
    (orderOf_injective T.subtype Subtype.val_injective (z : T)).trans hz
  have hZero : orderOf (x 0) ≠ 0 ∧ 2 ∣ orderOf (x 0) := by
    rw [hOrderZero]
    exact ⟨by decide, by decide⟩
  have hOne : orderOf (x 1) ≠ 0 ∧ 2 ∣ orderOf (x 1) := by
    rw [hOrderOne]
    exact ⟨by decide, by decide⟩
  have hTwo : orderOf (x 2) ≠ 0 ∧ 2 ∣ orderOf (x 2) := by
    rw [hOrderTwo]
    exact ⟨by decide, by decide⟩
  have hOrders : ∀ j : Fin 3, orderOf (x j) ≠ 0 ∧ 2 ∣ orderOf (x j) :=
    Fin.cases hZero (fun i => Fin.cases hOne (fun k => Fin.cases hTwo (fun i => Fin.elim0 i) k) i)
  refine ⟨hCentre.1, hCentral, ?_⟩
  intro j
  dsimp only
  let zA := ((z : T) : Subgroup.centralizer ({t} : Set B))
  let Z := Subgroup.zpowers zA
  let X := Subgroup.zpowers (x j)
  let X2 := Subgroup.zpowers ((x j) ^ 2)
  have hNot : zA ∉ X :=
    halfpower_excludes_cyclic_membership (x j) zA hzA (hOrders j).1 (hOrders j).2 (hHalf j)
  have hDisjoint : Disjoint X Z := disjoint_of_involution_not_mem X zA hzA hNot
  have hSquareLe : X2 ≤ X :=
    Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers (x j) 2)
  have hDisjointSquare : Disjoint X2 Z := hDisjoint.mono_left hSquareLe
  have hZCentral : Z ≤ Subgroup.center (Subgroup.centralizer ({t} : Set B)) :=
    Subgroup.zpowers_le.mpr hCentral
  obtain ⟨eH, heH⟩ := literal_multiplication_equiv Z X hZCentral hDisjoint.symm
  obtain ⟨eM, heM⟩ := literal_multiplication_equiv Z X2 hZCentral hDisjointSquare.symm
  exact ⟨hDisjoint, hDisjointSquare,
    sup_le le_sup_left (hSquareLe.trans le_sup_right), eH, eM, heH, heM⟩

end Feit.E6TwoOriginalCOMP4IntersectionR69
