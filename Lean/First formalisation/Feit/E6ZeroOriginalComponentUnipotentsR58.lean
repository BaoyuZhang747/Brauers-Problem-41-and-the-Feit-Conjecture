import Feit.E6ZeroOriginalComponentDiagramR58
import Feit.E6ZeroOrientedClassicalRestrictionR58
import Mathlib.GroupTheory.OrderOfElement

/-! The actual neutral E6 component fields, from the ordered root cycle.
Conjugation acts on the base connected centralizer V. Its unipotent action is
transported to the lifted centralizer U through the SAME canonical central-
isogeny pullback. The rational inner factor square is a pre-label structural
input. No lifted automorphism of U, finite surjectivity, product isomorphism,
or character-label rotation is assumed. Actual parameter/Frobenius/pinning
and canonical-27 identifications remain separate source applicability. -/
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Feit.E6ZeroOriginalComponentUnipotentsR58

open E6ZeroOriginalComponentDiagramR58 E6ZeroCyclicLabelsR53

private theorem component_cube (z : Equiv.Perm (Fin 7))
    (hcube : ∀ i, z (z (z i)) = i) : z ^ 3 = 1 := by
  apply Equiv.ext
  intro i
  simpa only [pow_succ, pow_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply] using hcube i

private theorem component_finite (z : Equiv.Perm (Fin 7))
    (hcube : ∀ i, z (z (z i)) = i) : IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, component_cube z hcube⟩

private theorem component_order (z : Equiv.Perm (Fin 7))
    (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1) : orderOf z = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime (component_cube z hcube)
  intro h
  have bad : (0 : Fin 7) = 1 := by simpa only [h, Equiv.Perm.one_apply] using hzero
  exact (by decide : (0 : Fin 7) ≠ 1) bad

/-- The component index is constructed from the actual generator's exponent. -/
def componentCode (z : Equiv.Perm (Fin 7))
    (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1) :
    Subgroup.zpowers z ≃ Fin 3 :=
  (finEquivZPowers (component_finite z hcube)).symm.trans
    (finCongr (component_order z hcube hzero))

/-- The same actual generator inside its cyclic subgroup. -/
def componentGenerator (z : Equiv.Perm (Fin 7)) : Subgroup.zpowers z :=
  ⟨z, ⟨(1 : ℤ), by simp⟩⟩

/-- The constructed code recovers each component as a power of the same generator. -/
theorem componentCode_power (z : Equiv.Perm (Fin 7))
    (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1)
    (c : Subgroup.zpowers z) :
    componentGenerator z ^ (componentCode z hcube hzero c).val = c := by
  apply Subtype.ext
  change z ^ ((finEquivZPowers (component_finite z hcube)).symm c).val = c.val
  exact pow_finEquivZPowers_symm_apply (component_finite z hcube) c

/-- The GM action upstairs is the conjugate of the actual downstairs action. -/
def transportedAction {C P Q : Type*} [Group C]
    (pullback : P ≃ Q) (action : C →* Equiv.Perm P) (c : C) : Equiv.Perm Q :=
  pullback.symm.trans ((action c).trans pullback)

variable {U V A : Type*} [Group U] [Group V] [Group A]
  (unipotentsV : Set (Irr V)) (unipotentsU : Set (Irr U))
  (z : Equiv.Perm (Fin 7))
  (hgraph : ∀ i j, adjacent i j → adjacent (z i) (z j))
  (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1)
  (actionV : Subgroup.zpowers z →* Equiv.Perm unipotentsV)
  (a0 : MulAut V) (pi : Fin 3 → V →* A) (inner : Fin 3 → A)
  (hcoordinate : ∀ i j : Fin 3,
    (∀ k : Fin 2, z (orderedFactor i k) = orderedFactor j k) →
    ∀ v : V, pi j (a0 v) = inner i * pi i v * (inner i)⁻¹)
  (hpositive : ∀ (psi : unipotentsV) (v : V),
    (actionV (componentGenerator z) psi).val v = psi.val (a0 v))
  (theta : Fin 3 → Irr A) (labelsV : Triple 3 → unipotentsV)
  (hproduct : ∀ i v, (labelsV i).val v =
    theta i.1 (pi 0 v) * theta i.2.1 (pi 1 v) * theta i.2.2 (pi 2 v))

include hgraph hcube hzero hcoordinate hpositive hproduct in
private theorem generator_labels (i : Triple 3) :
    actionV (componentGenerator z) (labelsV i) = labelsV (rot i) := by
  apply Subtype.ext
  apply Irr.ext
  intro v
  have hc0 : ∀ k : Fin 2, z (orderedFactor 0 k) = orderedFactor 1 k :=
    fun k => original_component_ordered_factors z hgraph hcube hzero 0 k
  have hc1 : ∀ k : Fin 2, z (orderedFactor 1 k) = orderedFactor 2 k :=
    fun k => original_component_ordered_factors z hgraph hcube hzero 1 k
  have hc2 : ∀ k : Fin 2, z (orderedFactor 2 k) = orderedFactor 0 k :=
    fun k => original_component_ordered_factors z hgraph hcube hzero 2 k
  have hp0 := hcoordinate 0 1 hc0 v
  have hp1 := hcoordinate 1 2 hc1 v
  have hp2 := hcoordinate 2 0 hc2 v
  simp only [hpositive, hproduct]
  rw [hp0, hp1, hp2]
  simp only [Irr.apply_conj, rot]
  ac_rfl

include hgraph hcube hzero hcoordinate hpositive hproduct in
private theorem power_labels (n : ℕ) (i : Triple 3) :
    actionV (componentGenerator z ^ n) (labelsV i) = labelsV ((rot^[n]) i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, Equiv.Perm.mul_apply]
    rw [generator_labels unipotentsV z hgraph hcube hzero actionV a0 pi inner
      hcoordinate hpositive theta labelsV hproduct i]
    rw [ih]
    rfl

variable (q : U →* V) (pullback : unipotentsV ≃ unipotentsU)
  (hpullback : ∀ (psi : unipotentsV) (x : U), (pullback psi).val x = psi.val (q x))
  (unipotent : Triple 3 → Irr U)
  (hlabels : ∀ i, (pullback (labelsV i)).val = unipotent i)

include hgraph hcoordinate hpositive hproduct hpullback hlabels in
/-- Exactly the original Source.factor_action, using the constructed component code.
The generator rotation is obtained from the pre-label point square and character
conjugacy invariance, then transported through the actual q pullback. -/
theorem original_factor_action (c : Subgroup.zpowers z) (i : Triple 3)
    (u : unipotentsU) (hu : u.val = unipotent i) :
    (transportedAction pullback actionV c u).val =
      unipotent ((rot^[(componentCode z hcube hzero c).val]) i) := by
  have hu' : u = pullback (labelsV i) := Subtype.ext (hu.trans (hlabels i).symm)
  subst u
  have hc : actionV c (labelsV i) =
      labelsV ((rot^[(componentCode z hcube hzero c).val]) i) := by
    calc
      actionV c (labelsV i) =
          actionV (componentGenerator z ^ (componentCode z hcube hzero c).val)
            (labelsV i) := congrArg (fun d => actionV d (labelsV i))
              (componentCode_power z hcube hzero c).symm
      _ = labelsV ((rot^[(componentCode z hcube hzero c).val]) i) :=
        power_labels unipotentsV z hgraph hcube hzero actionV a0 pi inner
          hcoordinate hpositive theta labelsV hproduct _ i
  apply Irr.ext
  intro x
  change (pullback (actionV c (pullback.symm (pullback (labelsV i))))).val x = _
  rw [pullback.symm_apply_apply, hpullback]
  rw [← hlabels, hpullback]
  exact congrArg (fun psi : unipotentsV => psi.val (q x)) hc

end Feit.E6ZeroOriginalComponentUnipotentsR58
