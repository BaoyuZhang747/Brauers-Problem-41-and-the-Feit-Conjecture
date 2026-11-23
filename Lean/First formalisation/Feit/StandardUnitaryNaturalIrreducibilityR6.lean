import Feit.StandardUnitaryCenterScalarR6
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The literal natural module of the identity-Gram finite unitary group is
irreducible. A nonidentity norm-one diagonal entry isolates a coordinate;
actual permutation units then give every coordinate vector. This argument
includes characteristic two and has no positive-dimension hypothesis. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryNaturalIrreducibilityR6
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open StandardUnitaryDeterminantQuotientR3 MatrixPermutationConjugationR3
open Matrix

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

theorem normOne_exists_ne_one :
    ∃z : normOneUnits F K hquad,(z.val : K)≠1 := by
  by_contra! hall
  letI : Subsingleton (normOneUnits F K hquad) := ⟨fun a b => by
    apply Subtype.ext
    apply Units.ext
    rw [hall a,hall b]⟩
  have hc : Nat.card (normOneUnits F K hquad)=1 := Nat.card_unique
  rw [FiniteFieldPowerIndexR3.normOneUnits_card] at hc
  have hp : 0<Nat.card F := Nat.card_pos
  omega

def natural : standardGU F K hquad n →*
    LinearMap.GeneralLinearGroup K (Fin n → K) :=
  Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (standardGU F K hquad n).subtype

theorem natural_injective : Function.Injective (natural F K hquad n) :=
  Matrix.GeneralLinearGroup.toLin.injective.comp Subtype.val_injective

theorem natural_apply (g : standardGU F K hquad n) (v : Fin n → K) :
    natural F K hquad n g • v=g.val.val *ᵥ v := rfl

theorem diagonal_difference (i : Fin n) (z : normOneUnits F K hquad)
    (v : Fin n → K) :
    (diagonalInGU F K hquad n i z).val.val *ᵥ v-v=
      Pi.single i (((z.val : K)-1)*v i) := by
  change Matrix.diagonal _ *ᵥ v-v=_
  funext j
  change (Matrix.diagonal _ *ᵥ v) j-v j=_
  rw [Matrix.mulVec_diagonal]
  by_cases hj : j=i
  · subst j
    simp [Pi.single_apply]
    ring
  · simp [hj,Pi.single_apply]

theorem permutation_single (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (permutationUnit K e).val *ᵥ Pi.single i (1:K)=Pi.single (e i) 1 := by
  funext j
  rw [Matrix.mulVec_single_one]
  change (permutationUnit K e).val j i=_
  rw [permutationUnit_apply]
  simp only [Pi.single_apply,Equiv.symm_apply_eq]

theorem invariant_submodule_eq_top (W : Submodule K (Fin n → K))
    (hW : ∀g : standardGU F K hquad n,∀v∈W,g.val.val *ᵥ v∈W)
    (hne : W≠⊥) : W=⊤ := by
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hi : ∃i : Fin n,v i≠0 := by
    by_contra! hi
    apply hv0
    funext i
    exact hi i
  obtain ⟨i,hi⟩ := hi
  obtain ⟨z,hz⟩ := normOne_exists_ne_one F K hquad
  have hdelta : Pi.single i (((z.val : K)-1)*v i)∈W := by
    rw [← diagonal_difference F K hquad n i z v]
    exact W.sub_mem (hW _ v hv) hv
  have hnz : ((z.val : K)-1)*v i≠0 := mul_ne_zero (sub_ne_zero.mpr hz) hi
  have hei : Pi.single i (1:K)∈W := by
    have hm := W.smul_mem (((z.val : K)-1)*v i)⁻¹ hdelta
    have he : (((z.val : K)-1)*v i)⁻¹ •
        Pi.single i (((z.val : K)-1)*v i)=Pi.single i (1:K) := by
      funext j
      by_cases hj : j=i
      · subst j
        simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,inv_mul_cancel₀ hnz]
      · simp [Pi.single_apply,hj]
    exact he ▸ hm
  have hej : ∀j : Fin n,Pi.single j (1:K)∈W := by
    intro j
    let g : standardGU F K hquad n :=
      ⟨permutationUnit K (Equiv.swap i j),
        StandardUnitaryCenterScalarR6.permutation_mem F K hquad n (Equiv.swap i j)⟩
    have hg := hW g (Pi.single i 1) hei
    change (permutationUnit K (Equiv.swap i j)).val *ᵥ Pi.single i (1:K)∈W at hg
    simpa only [permutation_single,Equiv.swap_apply_left] using hg
  apply top_unique
  intro w _
  have hs : (∑j : Fin n,w j • Pi.single j (1:K))∈W :=
    W.sum_mem (fun j _ => W.smul_mem (w j) (hej j))
  have he : (∑j : Fin n,w j • Pi.single j (1:K))=w := by
    funext i
    simp [Pi.single_apply]
  exact he ▸ hs

theorem natural_irreducible (W : Submodule K (Fin n → K))
    (hW : ∀g : standardGU F K hquad n,∀v∈W,natural F K hquad n g • v∈W)
    (hne : W≠⊥) : W=⊤ :=
  invariant_submodule_eq_top F K hquad n W hW hne

end Feit.StandardUnitaryNaturalIrreducibilityR6
