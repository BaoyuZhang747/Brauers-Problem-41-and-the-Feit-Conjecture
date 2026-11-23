import Feit.SkewLeviAmbientAction

/-! Full ambient commutation with skew F and exact agreement on fixed points. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data

open SkewFixedPoints CyclicQuotientActionExtension SkewLeviActionRotation

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

theorem psi_sigma (x : X) : D.ψ (D.sigma x) = D.sigma (D.ψ x) := by
  exact (D.conjugation (powerElement H a) x).trans
    (congrArg (fun h : H => D.K h (D.ψ x)) (powerElement_conjugation (H := H) (a := a)))

def diagonalPsi : (Fin (r + 1) → X) →* (Fin (r + 1) → X) :=
  MonoidHom.piMap (fun _ => D.ψ)

@[simp] theorem diagonalPsi_apply (x : Fin (r + 1) → X) (i : Fin (r + 1)) :
    D.diagonalPsi x i = D.ψ (x i) := rfl

theorem diagonalPsi_rotation (x : Fin (r + 1) → X) :
    D.diagonalPsi (rotation r D.sigma x) = rotation r D.sigma (D.diagonalPsi x) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp only [diagonalPsi_apply, rotation_last, D.psi_sigma]
  | cast i => simp only [diagonalPsi_apply, rotation_castSucc]

theorem diagonalPsi_ambientK (h : H) (x : Fin (r + 1) → X) :
    D.diagonalPsi (D.ambientK h x) =
      D.ambientK (conjugationAction H a h) (D.diagonalPsi x) := by
  funext i
  change D.ψ (D.K ((conjugationAction H a ^ i.val) h) (x i)) =
    D.K ((conjugationAction H a ^ i.val) (conjugationAction H a h)) (D.ψ (x i))
  rw [D.conjugation]
  have he : conjugationAction H a ((conjugationAction H a ^ i.val) h) =
      (conjugationAction H a ^ i.val) (conjugationAction H a h) := by
    change ((conjugationAction H a) * (conjugationAction H a ^ i.val)) h =
      ((conjugationAction H a ^ i.val) * (conjugationAction H a)) h
    rw [← pow_succ', ← pow_succ]
  rw [he]

theorem rotation_skewF (x : Fin (r + 1) → X) :
    rotation r D.sigma (skewF r D.sigma D.ψ x) = D.diagonalPsi x := by
  rw [skewF_eq]
  exact (rotation r D.sigma).apply_symm_apply _

theorem skewF_rotation (x : Fin (r + 1) → X) :
    skewF r D.sigma D.ψ (rotation r D.sigma x) =
      rotation r D.sigma (skewF r D.sigma D.ψ x) := by
  rw [D.rotation_skewF, skewF_eq]
  change (rotation r D.sigma).symm (D.diagonalPsi (rotation r D.sigma x)) = _
  rw [D.diagonalPsi_rotation, (rotation r D.sigma).symm_apply_apply]

theorem skewF_ambientK (h : H) (x : Fin (r + 1) → X) :
    skewF r D.sigma D.ψ (D.ambientK h x) =
      D.ambientK h (skewF r D.sigma D.ψ x) := by
  apply (rotation r D.sigma).injective
  rw [D.rotation_skewF, D.rotation_intertwines, D.rotation_skewF, D.diagonalPsi_ambientK]

include D in
/-- Membership in a subgroup follows from the actual cyclic-quotient generators. -/
theorem mem_of_subgroup_generator (P : Subgroup B)
    (hH : ∀ h : H, (h : B) ∈ P) (ha : a ∈ P) (b : B) : b ∈ P := by
  obtain ⟨x, rfl⟩ := toAmbient_surjective H a D.generates b
  change (x.left : B) * a ^ Multiplicative.toAdd x.right ∈ P
  exact P.mul_mem (hH x.left) (P.zpow_mem ha _)

/-- Actual automorphisms commuting with an endomorphism, including inverses. -/
def commutingAutomorphisms {Y : Type*} [Group Y] (f : Y →* Y) : Subgroup (MulAut Y) where
  carrier α := ∀ x, f (α x) = α (f x)
  one_mem' _ := rfl
  mul_mem' {α β} hα hβ x := by
    change f (α (β x)) = α (β (f x))
    rw [hα, hβ]
  inv_mem' {α} hα x := by
    apply α.injective
    change α (f (α.symm x)) = α (α.symm (f x))
    rw [← hα, α.apply_symm_apply, α.apply_symm_apply]

/-- Every element of the constructed B action preserves skew F on all tuples. -/
theorem ambientAction_commutes_skewF (b : B) (x : Fin (r + 1) → X) :
    skewF r D.sigma D.ψ (D.ambientAction b x) =
      D.ambientAction b (skewF r D.sigma D.ψ x) := by
  let P := (commutingAutomorphisms (skewF r D.sigma D.ψ)).comap D.ambientAction
  have hH (h : H) : (h : B) ∈ P := by
    change ∀ x, skewF r D.sigma D.ψ (D.ambientAction h x) = _
    rw [D.ambientAction_subgroup]
    exact D.skewF_ambientK h
  have ha : a ∈ P := by
    change ∀ x, skewF r D.sigma D.ψ (D.ambientAction a x) = _
    rw [D.ambientAction_generator]
    exact D.skewF_rotation
  exact D.mem_of_subgroup_generator P hH ha b x

/-- The ambient action agrees literally with the previously constructed
fixed-point action, with no new choice of action or fixed-point isomorphism. -/
theorem ambientAction_fixed_compatibility (b : B) (x : D.skewGroup) :
    D.ambientAction b x.val = (D.skewAction b x).val := by
  let P := (intertwiningPairs D.skewGroup.subtype).comap
    (D.skewAction.prod D.ambientAction)
  have hH (h : H) : (h : B) ∈ P := by
    intro x
    funext i
    change (D.skewAction h x).val i = D.ambientAction h x.val i
    rw [D.ambientAction_subgroup, D.ambientK_source_coordinate,
      D.skewAction_subgroup_coordinate]
  have ha : a ∈ P := by
    intro x
    change (D.skewAction a x).val = D.ambientAction a x.val
    rw [D.ambientAction_generator, D.skewAction_generator_coordinates]
    rfl
  exact (D.mem_of_subgroup_generator P hH ha b x).symm

theorem ambientAction_orbitTuple (b : B) (x : fixedSubgroup D.F) :
    D.ambientAction b (orbitTuple r D.ψ x.val) =
      orbitTuple r D.ψ (D.fixedAction b x).val := by
  have he := D.ambientAction_fixed_compatibility b (D.skewEquiv x)
  rw [D.skewEquiv_equivariant] at he
  exact he

end Feit.SkewFixedPointAction.Data
