import Feit.CyclicNormExtensionReturns
import Feit.E7ToralCyclotomicRatioR51

/-! The residual cubic character for the SAME prescribed upper extension.
The primary-supported extension is fixed before this construction. One
power of a fixed primitive root matches its actual return at the lift of 4.
Crossed-law commutation then forces the residual values to be cubic and
their coefficient action trivial, so the residual is an actual homomorphism.
Prime-to-three normalization and finite local-unit source coordinates are
separate earlier inputs; no profinite theory or final carrier is rebuilt. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalPhaseR51

open CyclicNormExtensionReturns CyclotomicKummerCocycle

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A)

def scalarReturn (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    cyclotomicClosureˣ :=
  LinearCharacterGalois.closure (returnLine N theta X K hK htheta hA sigma)
    (QuotientGroup.mk' N g)

theorem scalarReturn_mul
    (sigma delta : (IntermediateField.restrict hK).fixingSubgroup) :
    scalarReturn N theta X K hK htheta hA g (sigma * delta) =
      scalarReturn N theta X K hK htheta hA g sigma *
        Units.map sigma.val.toMonoidHom
          (scalarReturn N theta X K hK htheta hA g delta) := by
  apply Units.ext
  apply Subtype.ext
  simp only [scalarReturn, LinearCharacterGalois.closure_coe, returnLine_mul,
    MonoidHom.mul_apply, Units.val_mul, Units.coe_map,
    LinearCharacterGalois.coefficient_coe, IntermediateField.coe_mul] <;> rfl

/-- A single alpha and residual b are chosen from the given X before all
coefficient automorphisms. The residual is cubic and trivial at the 4-lift. -/
theorem exists_original_cubic_residual
    (M : ℕ) (hM : 0 < M)
    (hvalues : ∀ x : (N ⊔ Subgroup.zpowers (g ^ M) : Subgroup A), X (x : A) ∈ K)
    (hthree : cyclotomicField 3 ≤ K)
    (z : cyclotomicClosureˣ) (hz : IsPrimitiveRoot (z : cyclotomicClosure) (3 * M))
    (tau : (IntermediateField.restrict hK).fixingSubgroup)
    (htau : tau.val (z : cyclotomicClosure) = (z : cyclotomicClosure) ^ 4) :
    ∃ j : Fin M, ∃ b : (IntermediateField.restrict hK).fixingSubgroup →*
        cyclotomicClosureˣ,
      b tau = 1 ∧ (∀ sigma, b sigma ^ 3 = 1) ∧
      ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
        ratio (z ^ j.val) sigma.val * b sigma := by
  letI : NeZero M := ⟨hM.ne'⟩
  let a := scalarReturn N theta X K hK htheta hA g
  have ha (sigma delta) : a (sigma * delta) =
      a sigma * Units.map sigma.val.toMonoidHom (a delta) :=
    scalarReturn_mul N theta X K hK htheta hA g sigma delta
  have haroot (sigma) : a sigma ^ M = 1 := by
    have he := returnLine_generator_pow N theta X K hK htheta hA
      (N ⊔ Subgroup.zpowers (g ^ M)) le_sup_left hvalues g M
      ((show Subgroup.zpowers (g ^ M) ≤ N ⊔ Subgroup.zpowers (g ^ M)
        from le_sup_right) (Subgroup.mem_zpowers _)) sigma
    apply Units.ext
    apply Subtype.ext
    change ((a sigma : cyclotomicClosure) : ℂ) ^ M = 1
    rw [show ((a sigma : cyclotomicClosure) : ℂ) =
      (returnLine N theta X K hK htheta hA sigma (QuotientGroup.mk' N g) : ℂ)
        from LinearCharacterGalois.closure_coe _ _]
    exact congrArg Units.val he
  have hzbase : (((z : cyclotomicClosure) ^ M) : ℂ) ∈ K := by
    apply hthree
    apply mem_cyclotomicField_of_pow_eq_one
    change (((z : cyclotomicClosure) : ℂ) ^ M) ^ 3 = 1
    rw [← pow_mul, Nat.mul_comm M 3]
    exact congrArg (fun x : cyclotomicClosure => (x : ℂ)) hz.pow_eq_one
  have hr : IsPrimitiveRoot (ratio z tau.val : cyclotomicClosure) M :=
    E7ToralCyclotomicRatioR51.primitive_ratio_of_power 3 M 1
      (by decide) hM (by simp) z hz tau.val (by simpa using htau)
  obtain ⟨j, hj, he⟩ := hr.eq_pow_of_pow_eq_one
    (show (a tau : cyclotomicClosure) ^ M = 1 from congrArg Units.val (haroot tau))
  let alpha := z ^ j
  have halpha : ratio alpha tau.val = a tau := by
    apply Units.ext
    simpa only [alpha, ratio_val, Units.val_pow_eq_pow_val, map_pow, div_pow] using he
  have halphabase : (((alpha : cyclotomicClosure) ^ M) : ℂ) ∈ K := by
    change (((z : cyclotomicClosure) : ℂ) ^ j) ^ M ∈ K
    rw [pow_right_comm]
    exact K.pow_mem hzbase j
  let b := fun sigma : (IntermediateField.restrict hK).fixingSubgroup =>
    a sigma / ratio alpha sigma.val
  have hbtau : b tau = 1 := by simp only [b, halpha, div_self']
  have hb (sigma delta) : b (sigma * delta) =
      b sigma * Units.map sigma.val.toMonoidHom (b delta) := by
    change a (sigma * delta) / ratio alpha (sigma.val * delta.val) = _
    rw [ha, ratio_mul]
    dsimp only [b]
    rw [map_div]
    exact (div_mul_div_comm _ _ _ _).symm
  have hbroot (sigma) : b sigma ^ M = 1 := by
    rw [show b sigma = a sigma / ratio alpha sigma.val from rfl, div_pow,
      haroot, ratio_pow_eq_one K hK alpha halphabase sigma, div_self']
  have hz3 : IsPrimitiveRoot ((z : cyclotomicClosure) ^ 3) M := by
    have hh := hz.pow_of_dvd (by decide : 3 ≠ 0) (dvd_mul_right 3 M)
    simpa only [Nat.mul_div_cancel_left M (by decide : 0 < 3)] using hh
  have hact (w : cyclotomicClosureˣ) (hw : w ^ M = 1) :
      Units.map tau.val.toMonoidHom w = w ^ 4 := by
    obtain ⟨k, _, hk⟩ := hz3.eq_pow_of_pow_eq_one
      (show (w : cyclotomicClosure) ^ M = 1 from congrArg Units.val hw)
    apply Units.ext
    change tau.val (w : cyclotomicClosure) = (w : cyclotomicClosure) ^ 4
    rw [← hk, map_pow, map_pow, htau]
    simp only [← pow_mul]
    congr 1
    omega
  have hbcube (sigma) : b sigma ^ 3 = 1 := by
    have hcomm : tau * sigma = sigma * tau := Subtype.ext
      (@mul_comm' (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) _
        cyclotomicClosure_isAbelianGalois.toIsMulCommutative tau.val sigma.val)
    have heq := hb tau sigma
    rw [hcomm, hb, hbtau, map_one, mul_one, one_mul] at heq
    have hfour : b sigma = b sigma ^ 4 := heq.trans (hact _ (hbroot sigma))
    apply mul_left_cancel (a := b sigma)
    rw [mul_one, ← pow_succ']
    exact hfour.symm
  have hfix (sigma delta : (IntermediateField.restrict hK).fixingSubgroup) :
      Units.map sigma.val.toMonoidHom (b delta) = b delta := by
    have hmem : ((b delta : cyclotomicClosure) : ℂ) ∈ K := by
      apply hthree
      apply mem_cyclotomicField_of_pow_eq_one
      exact congrArg (fun w : cyclotomicClosureˣ => ((w : cyclotomicClosure) : ℂ))
        (hbcube delta)
    apply Units.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property
      (b delta : cyclotomicClosure) ((IntermediateField.mem_restrict hK _).mpr hmem)
  have hbmul (sigma delta) : b (sigma * delta) = b sigma * b delta := by
    rw [hb, hfix]
  have hb1 : b 1 = 1 := by
    have h := hbmul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (a := b 1) (h.symm.trans (mul_one (b 1)).symm)
  let bHom : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ :=
    { toFun := b, map_one' := hb1, map_mul' := hbmul }
  refine ⟨⟨j, hj⟩, bHom, hbtau, hbcube, ?_⟩
  intro sigma
  change a sigma = ratio alpha sigma.val * (a sigma / ratio alpha sigma.val)
  rw [← mul_div_assoc, mul_div_cancel_left]

end Feit.E8CubicOriginalPhaseR51
