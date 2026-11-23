import Feit.G2FixedSixCharacterR26
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.CharP.Two

/-! Canonical projectivization of the same F8 semidirect model.
The original fixed G2 group recognition remains separate. -/

noncomputable section
namespace Feit.G2ProjectiveSixModelR26
open G2F8CoefficientActionR26 G2FixedSixModelR26

abbrev PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8

theorem center_eq_bot : Subgroup.center SL = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  obtain ⟨r, hr, hrg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have hr2 : r ^ 2 = 1 := by simpa only [Fintype.card_fin] using hr
  have hr1 : r = 1 := by
    rcases sq_eq_one_iff.mp hr2 with h | h
    · exact h
    · exact h.trans (CharTwo.neg_eq 1)
  change g = 1
  apply Subtype.ext
  change (g : Matrix (Fin 2) (Fin 2) F8) = 1
  rw [← hrg, hr1, map_one]

def projectivization : SL →* PSL := QuotientGroup.mk' (Subgroup.center SL)

theorem projectivization_bijective : Function.Bijective projectivization := by
  constructor
  · apply (MonoidHom.ker_eq_bot_iff projectivization).mp
    exact (QuotientGroup.ker_mk' (Subgroup.center SL)).trans center_eq_bot
  · exact QuotientGroup.mk'_surjective (Subgroup.center SL)

def projectivizationEquiv : SL ≃* PSL :=
  MulEquiv.ofBijective projectivization projectivization_bijective

theorem projectivizationEquiv_apply (g : SL) :
    projectivizationEquiv g = projectivization g := rfl

def projectiveAction : Galois →* MulAut PSL :=
  (MulAut.congr projectivizationEquiv).toMonoidHom.comp coefficientAction

theorem projectiveAction_representative (σ : Galois) (g : SL) :
    projectiveAction σ (projectivization g) =
      projectivization (coefficientAction σ g) := by
  change projectivizationEquiv
    (coefficientAction σ (projectivizationEquiv.symm (projectivizationEquiv g))) =
      projectivizationEquiv (coefficientAction σ g)
  rw [MulEquiv.symm_apply_apply]

abbrev ProjectiveAmbient := PSL ⋊[projectiveAction] Galois

def ambientEquiv : Ambient ≃* ProjectiveAmbient :=
  SemidirectProduct.congr projectivizationEquiv (MulEquiv.refl Galois) (by
    intro σ
    ext g
    exact (projectiveAction_representative σ g).symm)

theorem ambientEquiv_left (g : Ambient) :
    (ambientEquiv g).left = projectivization g.left := rfl

theorem ambientEquiv_right (g : Ambient) :
    (ambientEquiv g).right = g.right := rfl

theorem ambientEquiv_v : ambientEquiv v =
    SemidirectProduct.inl (projectivization (MatrixNormCarrier.unipotent (1 : F8))) := by
  apply SemidirectProduct.ext
  · change projectivization v.left = _
    rw [v_left]
    rfl
  · rfl

theorem ambientEquiv_z : ambientEquiv z =
    SemidirectProduct.inr G2F8CoefficientActionR26.frobenius := by
  apply SemidirectProduct.ext
  · exact map_one projectivization
  · rfl

def projectiveEmbedding : C2 × C3 →* ProjectiveAmbient :=
  ambientEquiv.toMonoidHom.comp productEmbedding

theorem projectiveEmbedding_injective : Function.Injective projectiveEmbedding :=
  ambientEquiv.injective.comp productEmbedding_injective

theorem projectiveEmbedding_left_generator :
    projectiveEmbedding (Multiplicative.ofAdd 1, 1) = ambientEquiv v := by
  change ambientEquiv (productEmbedding _) = _
  rw [productEmbedding_left_generator]

theorem projectiveEmbedding_right_generator :
    projectiveEmbedding (1, Multiplicative.ofAdd 1) = ambientEquiv z := by
  change ambientEquiv (productEmbedding _) = _
  rw [productEmbedding_right_generator]

def projectiveProductEquiv : C2 × C3 ≃* projectiveEmbedding.range :=
  MonoidHom.ofInjective projectiveEmbedding_injective

theorem projective_range_card : Nat.card projectiveEmbedding.range = 6 := by
  rw [← Nat.card_congr projectiveProductEquiv.toEquiv,
    Nat.card_congr productEquiv.toEquiv]
  exact range_card

end Feit.G2ProjectiveSixModelR26
