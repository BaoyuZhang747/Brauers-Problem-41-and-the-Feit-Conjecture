import Feit.G2ProjectiveSixCharacterR26

/-! The canonical inner/field embedding for the same native PSL(2,8) model.
Surjectivity onto all automorphisms and original fixed-G2 recognition are separate. -/

noncomputable section
namespace Feit.G2ProjectiveAutomorphismEmbeddingR27
open G2F8CoefficientActionR26 G2FixedSixModelR26 G2ProjectiveSixModelR26
open SL2BruhatCoordinatesR19

private theorem coefficient_upper_one (σ : Galois) :
    coefficientAction σ (upper (1 : F8)) = upper (1 : F8) := by
  apply Subtype.ext
  ext i j
  change σ ((upper (1 : F8) : Matrix (Fin 2) (Fin 2) F8) i j) =
    (upper (1 : F8) : Matrix (Fin 2) (Fin 2) F8) i j
  rw [upper_coe]
  fin_cases i <;> fin_cases j <;> simp

private theorem coefficient_lower_one (σ : Galois) :
    coefficientAction σ (lower (1 : F8)) = lower (1 : F8) := by
  apply Subtype.ext
  ext i j
  change σ ((lower (1 : F8) : Matrix (Fin 2) (Fin 2) F8) i j) =
    (lower (1 : F8) : Matrix (Fin 2) (Fin 2) F8) i j
  rw [lower_coe]
  fin_cases i <;> fin_cases j <;> simp

private theorem eq_one_of_commute_transvections (g : SL)
    (hu : g * upper (1 : F8) = upper (1 : F8) * g)
    (hl : g * lower (1 : F8) = lower (1 : F8) * g) : g = 1 := by
  have hu00 : g 0 0 = g 0 0 + g 1 0 := by
    have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 0) hu
    simpa [Matrix.SpecialLinearGroup.coe_mul, upper_coe, Matrix.mul_apply,
      Fin.sum_univ_two] using h
  have hc : g 1 0 = 0 :=
    add_left_cancel (show g 0 0 + g 1 0 = g 0 0 + 0 by simpa using hu00.symm)
  have hu01 : g 0 0 + g 0 1 = g 0 1 + g 1 1 := by
    have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 1) hu
    simpa [Matrix.SpecialLinearGroup.coe_mul, upper_coe, Matrix.mul_apply,
      Fin.sum_univ_two] using h
  have hd : g 0 0 = g 1 1 :=
    add_right_cancel (show g 0 0 + g 0 1 = g 1 1 + g 0 1 by
      simpa only [add_comm] using hu01)
  have hl00 : g 0 0 + g 0 1 = g 0 0 := by
    have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 0) hl
    simpa [Matrix.SpecialLinearGroup.coe_mul, lower_coe, Matrix.mul_apply,
      Fin.sum_univ_two] using h
  have hb : g 0 1 = 0 :=
    add_left_cancel (show g 0 0 + g 0 1 = g 0 0 + 0 by simpa using hl00)
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  have hs : (g 0 0) ^ 2 = 1 := by
    simpa only [hb, hc, ← hd, mul_zero, sub_zero, pow_two] using hdet
  have ha : g 0 0 = 1 := by
    rcases sq_eq_one_iff.mp hs with h | h
    · exact h
    · exact h.trans (CharTwo.neg_eq 1)
  apply Subtype.ext
  change (g : Matrix (Fin 2) (Fin 2) F8) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, hc, ← hd, ha]

theorem coefficientAction_eq_conj (σ : Galois) (g : SL)
    (h : coefficientAction σ = MulAut.conj g) : g = 1 ∧ σ = 1 := by
  have hu : g * upper (1 : F8) * g⁻¹ = upper (1 : F8) := by
    exact (congrArg (fun f : MulAut SL => f (upper (1 : F8))) h).symm.trans
      (coefficient_upper_one σ)
  have hl : g * lower (1 : F8) * g⁻¹ = lower (1 : F8) := by
    exact (congrArg (fun f : MulAut SL => f (lower (1 : F8))) h).symm.trans
      (coefficient_lower_one σ)
  have hu' : g * upper (1 : F8) = upper (1 : F8) * g := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x : SL => x * g) hu
  have hl' : g * lower (1 : F8) = lower (1 : F8) * g := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x : SL => x * g) hl
  have hg := eq_one_of_commute_transvections g hu' hl'
  refine ⟨hg, coefficientAction_injective ?_⟩
  simpa only [hg, map_one] using h

theorem projectiveAction_eq_conj (σ : Galois) (x : PSL)
    (h : projectiveAction σ = MulAut.conj x) : x = 1 ∧ σ = 1 := by
  have hs : coefficientAction σ = MulAut.conj (projectivizationEquiv.symm x) := by
    apply MulEquiv.ext
    intro g
    apply projectivizationEquiv.injective
    calc
      projectivizationEquiv (coefficientAction σ g) =
          projectiveAction σ (projectivizationEquiv g) :=
        (projectiveAction_representative σ g).symm
      _ = MulAut.conj x (projectivizationEquiv g) :=
        congrArg (fun f : MulAut PSL => f (projectivizationEquiv g)) h
      _ = projectivizationEquiv
          (projectivizationEquiv.symm x * g * (projectivizationEquiv.symm x)⁻¹) := by
        simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  obtain ⟨hx, hσ⟩ := coefficientAction_eq_conj σ (projectivizationEquiv.symm x) hs
  refine ⟨?_, hσ⟩
  simpa only [MulEquiv.apply_symm_apply, map_one] using congrArg projectivizationEquiv hx

private theorem conjugation_equivariant (σ : Galois) :
    (MulAut.conj : PSL →* MulAut PSL).comp (projectiveAction σ).toMonoidHom =
      (MulAut.conj (projectiveAction σ)).toMonoidHom.comp MulAut.conj := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro y
  change projectiveAction σ x * y * (projectiveAction σ x)⁻¹ =
    projectiveAction σ (x * (projectiveAction σ).symm y * x⁻¹)
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]

def automorphismEmbedding : ProjectiveAmbient →* MulAut PSL :=
  SemidirectProduct.lift MulAut.conj projectiveAction conjugation_equivariant

theorem automorphismEmbedding_apply (a : ProjectiveAmbient) (x : PSL) :
    automorphismEmbedding a x = a.left * projectiveAction a.right x * a.left⁻¹ := rfl

theorem automorphismEmbedding_inl (x : PSL) :
    automorphismEmbedding (SemidirectProduct.inl x) = MulAut.conj x :=
  SemidirectProduct.lift_inl _ _ _ x

theorem automorphismEmbedding_inr (σ : Galois) :
    automorphismEmbedding (SemidirectProduct.inr σ) = projectiveAction σ :=
  SemidirectProduct.lift_inr _ _ _ σ

theorem automorphismEmbedding_injective : Function.Injective automorphismEmbedding := by
  apply (MonoidHom.ker_eq_bot_iff automorphismEmbedding).mp
  apply le_antisymm ?_ bot_le
  intro a ha
  change MulAut.conj a.left * projectiveAction a.right = 1 at ha
  have h : projectiveAction a.right = MulAut.conj a.left⁻¹ := by
    simpa only [map_inv] using (mul_eq_one_iff_eq_inv'.mp ha)
  obtain ⟨hl, hr⟩ := projectiveAction_eq_conj a.right a.left⁻¹ h
  change a = 1
  apply SemidirectProduct.ext
  · simpa only [inv_eq_one, SemidirectProduct.one_left] using hl
  · exact hr

theorem inner_inf_field :
    (MulAut.conj : PSL →* MulAut PSL).range ⊓ projectiveAction.range = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  change (∃ x, MulAut.conj x = a) ∧ (∃ σ, projectiveAction σ = a) at ha
  obtain ⟨⟨x, hx⟩, ⟨σ, hσ⟩⟩ := ha
  have h := projectiveAction_eq_conj σ x (hσ.trans hx.symm)
  change a = 1
  rw [← hx, h.1, map_one]

theorem automorphismEmbedding_v : automorphismEmbedding (ambientEquiv v) =
    MulAut.conj (projectivization (MatrixNormCarrier.unipotent (1 : F8))) := by
  rw [ambientEquiv_v, automorphismEmbedding_inl]

theorem automorphismEmbedding_z : automorphismEmbedding (ambientEquiv z) =
    projectiveAction G2F8CoefficientActionR26.frobenius := by
  rw [ambientEquiv_z, automorphismEmbedding_inr]

end Feit.G2ProjectiveAutomorphismEmbeddingR27
