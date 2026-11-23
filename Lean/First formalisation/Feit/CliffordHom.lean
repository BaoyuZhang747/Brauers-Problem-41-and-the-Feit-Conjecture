import Feit.CommonLift
import Feit.ProjectiveCochains
import Mathlib.RepresentationTheory.Intertwining

/-!
# The actual Clifford multiplicity-space action

Source: pinned round-08 final-release-e `parts/reduction.tex`, lines 119–128.
The multiplicity space is the genuine space of N-intertwining linear maps.
We construct h ↦ W(v) h P(v)⁻¹ and derive its preservation of that space,
its trivial action by N, and its inverse projective factor. No Clifford
bijection, evaluation isomorphism, or irreducibility consequence is assumed.
-/

namespace Feit.CliffordHom

open Feit.CommonLift Feit.ProjectiveCochains

noncomputable section

variable {K V E F : Type*} [Field K] [Group V]
variable [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
variable (N : Subgroup V) [N.Normal]
variable (ρ : Representation K N E)

/-- A literal projective extension of the actual normal-group representation.
Its covariance is a consequence proved below, rather than a structure field. -/
structure Extension where
  projective : V → E ≃ₗ[K] E
  factor : V ⧸ N → V ⧸ N → Kˣ
  normalized : IsNormalized factor
  mul : ∀ (v w : V) (x : E), projective v (projective w x) =
    (factor (QuotientGroup.mk' N v) (QuotientGroup.mk' N w) : K) • projective (v * w) x
  normal : ∀ (n : N) (x : E), projective (n : V) x = ρ n x

namespace Extension

variable {N ρ} (P : Extension N ρ)

@[simp] theorem projective_one (x : E) : P.projective 1 x = x := by
  simpa using P.normal 1 x

theorem projective_mul_normal (v : V) (n : N) (x : E) :
    P.projective v (ρ n x) = P.projective (v * (n : V)) x := by
  have hn : QuotientGroup.mk' N (n : V) = 1 :=
    (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  have hm := P.mul v (n : V) x
  rw [P.normal, hn, P.normalized.2, Units.val_one, one_smul] at hm
  exact hm

theorem projective_normal_mul (n : N) (v : V) (x : E) :
    ρ n (P.projective v x) = P.projective ((n : V) * v) x := by
  have hn : QuotientGroup.mk' N (n : V) = 1 :=
    (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  have hm := P.mul (n : V) v x
  rw [P.normal, hn, P.normalized.1, Units.val_one, one_smul] at hm
  exact hm

/-- Covariance follows from the normalized factor and exact normal restriction. -/
theorem covariance (v : V) (n : N) (x : E) :
    P.projective v (ρ n x) =
      ρ (MulAut.conjNormal v n) (P.projective v x) := by
  rw [P.projective_mul_normal, P.projective_normal_mul]
  have heq : (MulAut.conjNormal v n : V) * v = v * (n : V) := by
    change (v * (n : V) * v⁻¹) * v = v * (n : V)
    simp [mul_assoc]
  rw [heq]

theorem inverse_covariance (v : V) (n : N) (x : E) :
    (P.projective v).symm (ρ n x) =
      ρ (MulAut.conjNormal v⁻¹ n) ((P.projective v).symm x) := by
  apply (P.projective v).injective
  rw [LinearEquiv.apply_symm_apply, P.covariance, LinearEquiv.apply_symm_apply]
  have hn : MulAut.conjNormal v (MulAut.conjNormal v⁻¹ n) = n := by
    apply Subtype.ext
    change v * (v⁻¹ * (n : V) * (v⁻¹)⁻¹) * v⁻¹ = (n : V)
    simp [mul_assoc]
  rw [hn]

variable (W : Representation K V F)

/-- The actual N-multiplicity space of the ordinary representation W. -/
abbrev Multiplicity := Representation.IntertwiningMap ρ (W.comp N.subtype)

/-- The source formula, with well-definedness as an N-intertwiner proved here. -/
def actionMap (v : V) (h : Multiplicity (ρ := ρ) W) : Multiplicity (ρ := ρ) W where
  toLinearMap := (W v).comp (h.toLinearMap.comp (P.projective v).symm.toLinearMap)
  isIntertwining' n := by
    ext x
    change W v (h ((P.projective v).symm (ρ n x))) =
      W (n : V) (W v (h ((P.projective v).symm x)))
    rw [P.inverse_covariance, h.isIntertwining]
    change W v (W (v⁻¹ * (n : V) * (v⁻¹)⁻¹) (h ((P.projective v).symm x))) = _
    rw [inv_inv]
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    simp [mul_assoc]

@[simp] theorem actionMap_apply (v : V) (h : Multiplicity (ρ := ρ) W) (x : E) :
    P.actionMap W v h x = W v (h ((P.projective v).symm x)) := rfl

/-- The multiplicity-space action is K-linear in the intertwining map. -/
def action (v : V) : Module.End K (Multiplicity (ρ := ρ) W) where
  toFun := P.actionMap W v
  map_add' h k := by ext x; simp [actionMap_apply]
  map_smul' a h := by ext x; simp [actionMap_apply]

@[simp] theorem action_apply (v : V) (h : Multiplicity (ρ := ρ) W) (x : E) :
    P.action W v h x = W v (h ((P.projective v).symm x)) := rfl

/-- Evaluation intertwines the constructed multiplicity action and P with W. -/
theorem evaluation_equivariant (v : V) (h : Multiplicity (ρ := ρ) W) (x : E) :
    P.action W v h (P.projective v x) = W v (h x) := by
  simp

/-- N acts trivially on the actual multiplicity space. -/
theorem action_normal (n : N) : P.action W (n : V) = 1 := by
  ext h x
  change W (n : V) (h ((P.projective (n : V)).symm x)) = h x
  have hh := Representation.IntertwiningMap.isIntertwining ρ (W.comp N.subtype)
    h n ((P.projective (n : V)).symm x)
  change h (ρ n ((P.projective (n : V)).symm x)) =
    W (n : V) (h ((P.projective (n : V)).symm x)) at hh
  rw [← hh]
  congr 1
  rw [← P.normal, LinearEquiv.apply_symm_apply]

@[simp] theorem action_one : P.action W 1 = 1 := by
  simpa using P.action_normal W 1

/-- Inverting the actual projective multiplication gives the inverse scalar. -/
theorem inverse_mul (v w : V) (x : E) :
    (P.projective w).symm ((P.projective v).symm x) =
      ((P.factor (QuotientGroup.mk' N v) (QuotientGroup.mk' N w) : K)⁻¹) •
        (P.projective (v * w)).symm x := by
  apply (P.projective (v * w)).injective
  let a : K := P.factor (QuotientGroup.mk' N v) (QuotientGroup.mk' N w)
  have ha : a ≠ 0 := Units.ne_zero _
  have hm := P.mul v w ((P.projective w).symm ((P.projective v).symm x))
  simp only [LinearEquiv.apply_symm_apply] at hm
  change x = a • P.projective (v * w)
    ((P.projective w).symm ((P.projective v).symm x)) at hm
  change P.projective (v * w) ((P.projective w).symm ((P.projective v).symm x)) =
    P.projective (v * w) (a⁻¹ • (P.projective (v * w)).symm x)
  rw [map_smul, LinearEquiv.apply_symm_apply]
  calc
    _ = a⁻¹ • (a • P.projective (v * w)
        ((P.projective w).symm ((P.projective v).symm x))) := by simp [smul_smul, ha]
    _ = a⁻¹ • x := congrArg (fun y : E => a⁻¹ • y) hm.symm

/-- The constructed action has exactly the inverse inflated projective factor. -/
theorem action_mul (v w : V) :
    P.action W v * P.action W w =
      ((P.factor (QuotientGroup.mk' N v) (QuotientGroup.mk' N w) : K)⁻¹) •
        P.action W (v * w) := by
  ext h x
  change W v (W w (h ((P.projective w).symm ((P.projective v).symm x)))) =
    ((P.factor (QuotientGroup.mk' N v) (QuotientGroup.mk' N w) : K)⁻¹) •
      W (v * w) (h ((P.projective (v * w)).symm x))
  rw [P.inverse_mul, map_smul, map_smul, map_smul]
  rw [← Module.End.mul_apply, ← map_mul]

theorem action_mul_left_normal (n : N) (v : V) :
    P.action W ((n : V) * v) = P.action W v := by
  have hn : QuotientGroup.mk' N (n : V) = 1 :=
    (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  have hm := P.action_mul W (n : V) v
  rw [P.action_normal, one_mul, hn, P.normalized.1, Units.val_one, inv_one, one_smul] at hm
  exact hm.symm

/-- A transversal for the genuine quotient, with no additional supplement input. -/
def fullCover : ∀ v : V, ∃ n : N, ∃ u : (⊤ : Subgroup V), v = (n : V) * (u : V) :=
  fun v => ⟨1, ⟨v, Subgroup.mem_top v⟩, (one_mul v).symm⟩

/-- The inverse-factor action on the genuine quotient N-cosets. -/
def quotientAction (q : V ⧸ N) : Module.End K (Multiplicity (ρ := ρ) W) :=
  P.action W (representative N ⊤ (fullCover (N := N)) q : V)

/-- Inflating the quotient action recovers the literal source formula. -/
theorem quotientAction_mk (v : V) :
    P.quotientAction W (QuotientGroup.mk' N v) = P.action W v := by
  have hv := normalPart_factor N ⊤ (fullCover (N := N)) v
  calc
    _ = P.action W ((normalPart N ⊤ (fullCover (N := N)) v : V) *
        (representative N ⊤ (fullCover (N := N)) (QuotientGroup.mk' N v) : V)) :=
      (P.action_mul_left_normal W _ _).symm
    _ = _ := by rw [hv]

/-- The descended action has inverse factor on V/N itself. -/
theorem quotientAction_mul (q r : V ⧸ N) :
    P.quotientAction W q * P.quotientAction W r =
      ((P.factor q r : K)⁻¹) • P.quotientAction W (q * r) := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N r
  rw [← map_mul, P.quotientAction_mk, P.quotientAction_mk, P.quotientAction_mk]
  exact P.action_mul W v w

@[simp] theorem quotientAction_one : P.quotientAction W 1 = 1 := by
  simpa using P.quotientAction_mk W 1

end Extension
end
end Feit.CliffordHom
