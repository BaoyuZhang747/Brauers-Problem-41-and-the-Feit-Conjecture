import Feit.CorrectedProjectiveMatchedPairR2
import Feit.E7MixedOriginalCoverGeometryR49

/-! The actual mixed upper matrices and scalar lower line give a matched
pair on their SAME finite C2 cover. Original action faithfulness supplies
the centralizer scalars; common returns are the intermediate native output
of E7MixedSameXReturnsR49, not a new cited source. Original normal trace,
lower trace/field and subgroup properness remain explicit for the original
construction caller. No automorphism-image enlargement is claimed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedScalarCoverMatchedR49
open ProjectiveMatrixDuality CentralCocycleExtension
  E7MixedQuotientCocycleR48 E7MixedUpperLinearizationR49

variable {I : Type} [Group I] [Finite I]
  (N : Subgroup I) [N.Normal] (f : ℕ) (hf : 2∣f)
  (model : (I⧸N) ≃* C2 × Cf f)
  (iota : C2 →* cyclotomicClosureˣ)
  (H : Subgroup I) (hNH : N⊔H=⊤) (hM : N⊓H<N)
  (hfaithful : Function.Injective (conjugationAction N))
  {r : ℕ} (P : I → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (Q : H → cyclotomicClosureˣ)
  (hP1 : P 1=1) (hQ1 : Q 1=1)
  (hPmul : ∀ x y, P x*P y=scalar
    (iota (finiteCocycle N f hf model (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)))*P (x*y))
  (hQmul : ∀ x y : H, Q x*Q y=
    iota (finiteCocycle N f hf model (QuotientGroup.mk' N x.val) (QuotientGroup.mk' N y.val))*Q (x*y))
  (chi : OrdinaryIrreducibleCharacter N)
  (beta : OrdinaryIrreducibleCharacter (N⊓H : Subgroup I))
  (hchi : ∀ n : N,
    ((Matrix.trace (P n.val : Matrix (Fin r) (Fin r) cyclotomicClosure) : cyclotomicClosure) : ℂ)=
      chi.character n)
  (hbeta : ∀ x : (N⊓H : Subgroup I), ((Q ⟨x.val,x.property.2⟩ : cyclotomicClosure) : ℂ)=
    beta.character x)
  (K : IntermediateField ℚ ℂ) (hK : K≤cyclotomicClosure)
  (hfield : beta.field=K)
  (hreturns : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    ∃ (v : I⧸N → cyclotomicClosureˣ)
      (A : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ),
      (∀ x : I, A*coefficient sigma.val.toRingEquiv (P x)=
        scalar (v (QuotientGroup.mk' N x))*P x*A) ∧
      (∀ x : H, coefficient sigma.val.toRingEquiv (scalar (ι := Fin 1) (Q x))=
        scalar (v (QuotientGroup.mk' N x.val))*scalar (ι := Fin 1) (Q x)))

include hNH hM hfaithful hP1 hQ1 hPmul hQmul hchi hbeta hfield hreturns in
theorem same_finite_cover_matched :
    Nonempty (CyclotomicMatchedPairData
      (normal N (finiteCocycle N f hf model))
      (lower N (finiteCocycle N f hf model) H)
      (CocycleCoverGeometryR2.normalCharacter N (finiteCocycle N f hf model) chi)
      (conjugationImage (normal N (finiteCocycle N f hf model)))) := by
  have hCbot : Subgroup.centralizer (N : Set I)=⊥ := by
    rw [←conjugationAction_ker,MonoidHom.ker_eq_bot_iff]
    exact hfaithful
  have hC : Subgroup.centralizer (N : Set I)≤H := by rw [hCbot]; exact bot_le
  have hc1 (c : Subgroup.centralizer (N : Set I)) : c.val=1 := by
    have hc : c.val∈(⊥ : Subgroup I) := (le_of_eq hCbot) c.property
    exact hc
  let Qmat : H → (Matrix (Fin 1) (Fin 1) cyclotomicClosure)ˣ := fun x => scalar (Q x)
  have hQmat1 : Qmat 1=1 := by simp only [Qmat,hQ1,map_one]
  have hQmatmul (x y : H) : Qmat x*Qmat y=scalar
      (iota (finiteCocycle N f hf model (QuotientGroup.mk' N x.val) (QuotientGroup.mk' N y.val)))*Qmat (x*y) := by
    dsimp only [Qmat]
    rw [←map_mul,hQmul,map_mul]
  refine ⟨CorrectedProjectiveMatchedPairR2.matchedPair N (finiteCocycle N f hf model) iota H
    P Qmat hP1 hQmat1 hPmul hQmatmul hNH hC hM chi beta hchi ?_
    (fun _ => 1) ?_ ?_ ?_⟩
  · intro x
    simpa only [Qmat,scalar_coe,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
      Nat.cast_one,smul_eq_mul,mul_one] using hbeta x
  · intro c
    rw [hc1,hP1,map_one]
  · intro c
    have he : (⟨c.val,hC c.property⟩ : H)=1 := Subtype.ext (hc1 c)
    simp only [Qmat,he,hQ1,map_one]
  · intro sigma hfix
    have hs : sigma∈(IntermediateField.restrict hK).fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
      intro z hz
      apply hfix z
      rw [hfield]
      exact (IntermediateField.mem_restrict hK z).mp hz
    obtain ⟨v,A,hP,hQ⟩ := hreturns ⟨sigma,hs⟩
    refine ⟨v,A,1,hP,?_⟩
    intro x
    simpa only [Qmat,one_mul,mul_one] using hQ x

set_option pp.maxSteps 20000 in
#check same_finite_cover_matched
end Feit.E7MixedScalarCoverMatchedR49
