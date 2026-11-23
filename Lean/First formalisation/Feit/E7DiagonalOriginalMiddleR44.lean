import Feit.E7DiagonalOddAutomorphismR44
import Feit.B3OddMiddleDualityR44
import Feit.B3RationalPairQuadraticR44
import Feit.CyclotomicConjugation

/-! The Lang-derived diagonal automorphism on the literal odd-middle
subgroup of the original N semidirect <phi>. The actual subgroup equivalence
preserves N, its character and quotient. A rational diagonal pair chooses
identity or this same Lang-derived automorphism for odd duality; no alternate
actor, middle-duality premise, or extension is supplied. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7DiagonalOriginalMiddleR44
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry CharacterExtensions
open B3OddMiddleDualityR44

variable {N : Type*} [Group N] (phi : MulAut N) (k : ℕ)

def middleEquiv : Ambient (phi ^ k) ≃* middle phi k where
  toFun y := ⟨⟨y.left, ⟨y.right.val,
      power_subgroup_le phi k y.right.property⟩⟩,
    (mem_middle phi k _).mpr y.right.property⟩
  invFun y := ⟨y.val.left, ⟨y.val.right.val, (mem_middle phi k y.val).mp y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem middleEquiv_left (y : Ambient (phi ^ k)) :
    (middleEquiv phi k y).val.left = y.left := rfl

@[simp] theorem middleEquiv_symm_left (y : middle phi k) :
    ((middleEquiv phi k).symm y).left = y.val.left := rfl

def transport (j : MulAut (Ambient (phi ^ k))) : MulAut (middle phi k) :=
  (middleEquiv phi k).symm.trans (j.trans (middleEquiv phi k))

variable (j : MulAut (Ambient (phi ^ k)))
    (hquot : ∀ y, QuotientGroup.mk' (normal (phi ^ k)) (j y) =
      QuotientGroup.mk' (normal (phi ^ k)) y)

include hquot in
theorem transport_right (y : middle phi k) :
    (transport phi k j y).val.right = y.val.right := by
  apply Subtype.ext
  have h := congrArg (quotientEquiv (phi ^ k))
    (hquot ((middleEquiv phi k).symm y))
  change (j ((middleEquiv phi k).symm y)).right = ((middleEquiv phi k).symm y).right at h
  exact congrArg (fun q : Subgroup.zpowers (phi ^ k) => q.val) h

include hquot in
theorem transport_normal :
    ((normal phi).subgroupOf (middle phi k)).map
      (transport phi k j).toMonoidHom = (normal phi).subgroupOf (middle phi k) := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    change (transport phi k j v).val.right = 1
    rw [transport_right phi k j hquot]
    exact hv
  · intro hy
    refine ⟨(transport phi k j).symm y, ?_, (transport phi k j).apply_symm_apply y⟩
    change ((transport phi k j).symm y).val.right = 1
    have h := transport_right phi k j hquot ((transport phi k j).symm y)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm.trans hy

include hquot in
theorem transport_quotient (y : middle phi k) :
    QuotientGroup.mk' ((normal phi).subgroupOf (middle phi k)) (transport phi k j y) =
      QuotientGroup.mk' ((normal phi).subgroupOf (middle phi k)) y := by
  apply QuotientGroup.eq.mpr
  change (((transport phi k j y).val)⁻¹ * y.val).right = 1
  change (SemidirectProduct.rightHom : Ambient phi →* _) (_⁻¹ * _) = 1
  rw [map_mul, map_inv]
  change ((transport phi k j y).val.right)⁻¹ * y.val.right = 1
  rw [transport_right phi k j hquot]
  exact inv_mul_cancel y.val.right

variable [Finite N] (rho : OrdinaryIrreducibleCharacter N)

include hquot in
theorem transport_duality (delta : MulAut N)
    (hjn : ∀ n : N, j (SemidirectProduct.inl n) = SemidirectProduct.inl (delta n))
    (hdual : ∀ n, rho.character (delta n) = star (rho.character n))
    (n : (normal phi).subgroupOf (middle phi k)) :
    normalCharacter (normal phi)
        (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm))
        (middle phi k) le_sup_left
        (subgroupAut ((normal phi).subgroupOf (middle phi k))
          (transport phi k j) (transport_normal phi k j hquot) n) =
      star (normalCharacter (normal phi)
        (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm))
        (middle phi k) le_sup_left n) := by
  rw [CharacterExtensions.normalCharacter_apply, CharacterExtensions.normalCharacter_apply]
  change rho.character (j ((middleEquiv phi k).symm n.val)).left =
    star (rho.character n.val.val.left)
  have he : (middleEquiv phi k).symm n.val =
      (SemidirectProduct.inl n.val.val.left : Ambient (phi ^ k)) := by
    apply SemidirectProduct.ext
    · rfl
    · apply Subtype.ext
      change (n.val.val.right : MulAut N) = 1
      exact congrArg (fun q : Subgroup.zpowers phi => (q : MulAut N))
        (show n.val.val.right = 1 from n.property)
  rw [he, hjn]
  exact hdual n.val.val.left

/-- A rational pair yields exactly the two possible complex-conjugation
behaviours of this same ordinary character. -/
theorem real_or_diagonal_dual (delta : MulAut N)
    (hne : ¬ ∀ n, rho.character (delta n) = rho.character n)
    (hsum : ∀ n, ∃ r : ℚ, rho.character n + rho.character (delta n) = (r : ℂ))
    (hN : BrauerRealisationInput N) :
    (∀ n, rho.character n = star (rho.character n)) ∨
      (∀ n, rho.character (delta n) = star (rho.character n)) := by
  let chi : Irr N := Irr.ofOrdinary rho
  let psi : Irr N := Irr.ofOrdinary (rho.pullbackOfEquiv delta)
  have hp : chi ≠ psi := by
    intro he
    apply hne
    intro n
    exact (congrArg (fun r : Irr N => r n) he).symm
  have h := B3RationalPairQuadraticR44.conjugate_mem_pair hN chi psi hp hsum
    closureConjugation
  rcases h with h | h
  · left
    intro n
    have hv := congrArg (fun r : Irr N => r n) h
    rw [Irr.galoisConjugate_apply, closureConjugation_coe, Irr.closureValue_coe] at hv
    exact hv.symm
  · right
    intro n
    have hv := congrArg (fun r : Irr N => r n) h
    rw [Irr.galoisConjugate_apply, closureConjugation_coe, Irr.closureValue_coe] at hv
    exact hv.symm

/-- Literal odd-middle duality for the original diagonal-pair argument.
F is the positive Fp^(2^a) on algebraic points; its m-th fixed group is N. -/
theorem exists_original_middle_duality
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    {X : Type*} [Group X] (F : X →* X) (i : N →* X) (hi : Function.Injective i)
    (x : X) (z : N) (delta : MulAut N)
    (hb : ∀ n, i ((phi ^ (2 ^ a)) n) = F (i n))
    (hdelta : ∀ n, i (delta n) = x * i n * x⁻¹)
    (hfixed : ∀ y : X, F^[m] y = y → ∃ n : N, i n = y)
    (hz : i z ∈ Subgroup.center X) (hz2 : (i z) ^ 2 = 1)
    (hFz : F (i z) = i z) (hLang : x⁻¹ * F^[m] x = i z)
    (hne : ¬ ∀ n, rho.character (delta n) = rho.character n)
    (hsum : ∀ n, ∃ r : ℚ, rho.character n + rho.character (delta n) = (r : ℂ))
    (hN : BrauerRealisationInput N) :
    ∃ d : MulAut (middle phi (2 ^ a)),
      ∃ hd : ((normal phi).subgroupOf (middle phi (2 ^ a))).map d.toMonoidHom =
          (normal phi).subgroupOf (middle phi (2 ^ a)),
      (∀ n, normalCharacter (normal phi)
          (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm))
          (middle phi (2 ^ a)) le_sup_left
          (subgroupAut ((normal phi).subgroupOf (middle phi (2 ^ a))) d hd n) =
        star (normalCharacter (normal phi)
          (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm))
          (middle phi (2 ^ a)) le_sup_left n)) ∧
      (∀ y, QuotientGroup.mk' ((normal phi).subgroupOf (middle phi (2 ^ a))) (d y) =
        QuotientGroup.mk' ((normal phi).subgroupOf (middle phi (2 ^ a))) y) := by
  rcases real_or_diagonal_dual rho delta hne hsum hN with hreal | hdual
  · have hc : Commute (1 : MulAut N) (phi ^ (2 ^ a)) := Commute.one_left _
    exact ⟨B3OddMiddleDualityR44.automorphism phi (2 ^ a) 1 hc,
      B3OddMiddleDualityR44.normal_map phi (2 ^ a) 1 hc,
      B3OddMiddleDualityR44.duality_on_normal phi (2 ^ a) 1 hc rho hreal,
      B3OddMiddleDualityR44.quotient_fixed phi (2 ^ a) 1 hc⟩
  · have ho : orderOf (phi ^ (2 ^ a)) = m := by
      rw [orderOf_pow_of_dvd (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
        (by rw [horder]; exact dvd_mul_right _ _), horder]
      exact Nat.mul_div_right m (pow_pos (by decide : 0 < (2 : ℕ)) a)
    obtain ⟨t, ht, j, hj, hq, hnj, hjgen⟩ :=
      E7DiagonalOddAutomorphismR44.exists_original_automorphism
        (phi ^ (2 ^ a)) delta F m hm i hi x z ho hb hdelta hfixed hz hz2 hFz hLang
    exact ⟨transport phi (2 ^ a) j, transport_normal phi (2 ^ a) j hq,
      transport_duality phi (2 ^ a) j hq rho delta hnj hdual,
      transport_quotient phi (2 ^ a) j hq⟩

end Feit.E7DiagonalOriginalMiddleR44
