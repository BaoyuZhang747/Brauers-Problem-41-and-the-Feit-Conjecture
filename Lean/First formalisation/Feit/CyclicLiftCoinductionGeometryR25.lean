import Feit.CyclicLiftLeviProjectionR25

/-! Canonical cyclic-coordinate factorization for the actual stable parabolic
carrier. Its discrepancy lies in the original parabolic, derived from the
actual carrier intersection rather than supplied as a decomposition premise. -/
noncomputable section
namespace Feit.CyclicLiftCoinductionGeometryR25
open CyclicAutomorphismAmbient (Ambient normal generatorAut)
open CyclicLiftGeometryR14 (lower lift)
open CyclicLiftQuotientR14 (carrier generator)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (P : Subgroup S) (hP : P.map phi.toMonoidHom = P)

local notation "HP" => carrier phi P 1

theorem inr_mem (r : Subgroup.zpowers phi) :
    (SemidirectProduct.inr r : Ambient phi) ∈ HP := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp r.property
  have hr : generatorAut phi ^ z = r := Subtype.ext hz
  rw [← hr, map_zpow]
  exact (HP).zpow_mem
    (show (SemidirectProduct.inr (generatorAut phi) : Ambient phi) ∈ HP from
      NormalizerCyclicQuotientR14.generator_mem (lower phi P) (lift phi 1)) z

def rightLift : Subgroup.zpowers phi →* HP :=
  (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi).codRestrict
    HP (inr_mem phi P)

theorem rightLift_val (r : Subgroup.zpowers phi) :
    (rightLift phi P r : Ambient phi) = SemidirectProduct.inr r := rfl

theorem rightLift_generator : rightLift phi P (generatorAut phi) = generator phi P 1 :=
  Subtype.ext rfl

include hP in
theorem left_mem_of_right_one (h : HP) (hh : (h : Ambient phi).right = 1) :
    (h : Ambient phi).left ∈ P := by
  have hn : (h : Ambient phi) ∈ normal phi := hh
  have hl : (h : Ambient phi) ∈ lower phi P :=
    (CyclicLiftQuotientR14.intersection phi P 1 hP (Subgroup.one_mem _)
      (orderOf phi) rfl (map_one phi) (by simpa only [one_pow] using P.one_mem)).le
      ⟨h.property, hn⟩
  obtain ⟨p, hp, he⟩ := hl
  exact (congrArg (fun a : Ambient phi => a.left) he) ▸ hp

def tail (a : Ambient phi) : S := (a.right : MulAut S).symm a.left

theorem decomposition (a : Ambient phi) :
    (rightLift phi P a.right : Ambient phi) * SemidirectProduct.inl (tail phi a) = a := by
  apply SemidirectProduct.ext
  · change (1 : S) * (a.right : MulAut S) ((a.right : MulAut S).symm a.left) = a.left
    rw [MulEquiv.apply_symm_apply, one_mul]
  · change a.right * 1 = a.right
    exact mul_one _

def transition (h : HP) (a : Ambient phi) : HP :=
  (rightLift phi P ((h : Ambient phi) * a).right)⁻¹ * h * rightLift phi P a.right

theorem transition_right (h : HP) (a : Ambient phi) :
    (transition phi P h a : Ambient phi).right = 1 := by
  change (((SemidirectProduct.inr ((h : Ambient phi) * a).right)⁻¹ *
    (h : Ambient phi)) * SemidirectProduct.inr a.right).right = 1
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
    SemidirectProduct.right_inr]
  group

def transitionElement (h : HP) (a : Ambient phi) : P :=
  ⟨(transition phi P h a : Ambient phi).left,
    left_mem_of_right_one phi P hP _ (transition_right phi P h a)⟩

theorem transition_eq_lower (h : HP) (a : Ambient phi) :
    transition phi P h a = lowerHom phi P 1 (transitionElement phi P hP h a) := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · rfl
  · exact transition_right phi P h a

theorem transition_mul (h : HP) (a : Ambient phi) :
    rightLift phi P ((h : Ambient phi) * a).right *
      lowerHom phi P 1 (transitionElement phi P hP h a) = h * rightLift phi P a.right := by
  rw [← transition_eq_lower]
  unfold transition
  group

theorem tail_mul (h : HP) (a : Ambient phi) :
    tail phi ((h : Ambient phi) * a) = (transitionElement phi P hP h a : S) * tail phi a := by
  apply SemidirectProduct.inl_injective (φ := (Subgroup.zpowers phi).subtype)
  calc
    SemidirectProduct.inl (tail phi ((h : Ambient phi) * a)) =
        (rightLift phi P ((h : Ambient phi) * a).right : Ambient phi)⁻¹ *
          ((h : Ambient phi) * a) :=
      (eq_inv_mul_iff_mul_eq).mpr (decomposition phi P ((h : Ambient phi) * a))
    _ = (rightLift phi P ((h : Ambient phi) * a).right : Ambient phi)⁻¹ *
        ((h : Ambient phi) * ((rightLift phi P a.right : Ambient phi) *
          SemidirectProduct.inl (tail phi a))) :=
      congrArg (fun y : Ambient phi =>
        (rightLift phi P ((h : Ambient phi) * a).right : Ambient phi)⁻¹ *
          ((h : Ambient phi) * y)) (decomposition phi P a).symm
    _ = (transition phi P h a : Ambient phi) * SemidirectProduct.inl (tail phi a) := by
      change _ = (((rightLift phi P ((h : Ambient phi) * a).right : Ambient phi)⁻¹ *
        (h : Ambient phi)) * (rightLift phi P a.right : Ambient phi)) * SemidirectProduct.inl (tail phi a)
      group
    _ = SemidirectProduct.inl (transitionElement phi P hP h a : S) *
        SemidirectProduct.inl (tail phi a) := by rw [transition_eq_lower phi P hP h a]; rfl
    _ = SemidirectProduct.inl ((transitionElement phi P hP h a : S) * tail phi a) :=
      (map_mul SemidirectProduct.inl _ _).symm

end Feit.CyclicLiftCoinductionGeometryR25
