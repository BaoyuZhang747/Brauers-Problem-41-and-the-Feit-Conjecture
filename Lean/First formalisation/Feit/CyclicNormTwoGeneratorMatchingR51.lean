import Feit.CyclicNormMatchingReturns

/-! Propagate the SAME actual crossed returns from two quotient generators.
The equality locus is the retained cocycle agreement subgroup; neither return
is replaced by a homomorphism. The field matcher keeps the same chosen upper,
cyclic carrier generator and Kummer phase. Kernel equality follows internally
from the two actual value-field containments. Phase/support/CRT construction
and the original toral source application remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.CyclicNormTwoGeneratorMatchingR51

section Agreement
variable {Γ Q L : Type*} [Group Γ] [Group Q] [Group L]
    (u : Γ →* MulAut L) (a b : Γ → L)

theorem eq_of_two_generators_and_kernel
    (ha : CyclicNormCocycle.IsCocycle u a) (hb : CyclicNormCocycle.IsCocycle u b)
    (pi : Γ →* Q) (tau2 tau3 : Γ)
    (hgen : Subgroup.zpowers (pi tau2) ⊔ Subgroup.zpowers (pi tau3) = ⊤)
    (h2 : a tau2 = b tau2) (h3 : a tau3 = b tau3)
    (hker : ∀ sigma, pi sigma = 1 → a sigma = b sigma) : a = b := by
  let P := CyclicNormCocycle.agreement u a b ha hb
  have h2P : tau2 ∈ P := h2
  have h3P : tau3 ∈ P := h3
  have himage : P.map pi = ⊤ := by
    apply top_le_iff.mp
    rw [← hgen]
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      exact Subgroup.mem_map.mpr ⟨tau2,h2P,rfl⟩
    · apply Subgroup.zpowers_le.mpr
      exact Subgroup.mem_map.mpr ⟨tau3,h3P,rfl⟩
  funext sigma
  have hm : pi sigma ∈ P.map pi := by rw [himage]; trivial
  obtain ⟨x,hx,hpx⟩ := Subgroup.mem_map.mp hm
  have hdelta : x⁻¹ * sigma ∈ P := by
    apply hker
    rw [map_mul, map_inv, hpx, inv_mul_cancel]
  have hresult : sigma ∈ P := by
    simpa only [mul_inv_cancel_left] using P.mul_mem hx hdelta
  exact hresult
end Agreement

section OriginalReturns
variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)
    {g : A ⧸ N} (hg : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers g)
    (t : cyclotomicClosureˣ)
    (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

theorem returnLine_eq_kummer_two
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (tau2 tau3 : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen :
      Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau2) ⊔
      Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau3) = ⊤)
    (h2 : CyclicNormExtensionReturns.returnLine N theta X K (hKE.trans hE) htheta hA tau2 g =
      CyclotomicKummerCocycle.complexRatio t tau2.val)
    (h3 : CyclicNormExtensionReturns.returnLine N theta X K (hKE.trans hE) htheta hA tau3 g =
      CyclotomicKummerCocycle.complexRatio t tau3.val) :
    CyclicNormExtensionReturns.returnLine N theta X K (hKE.trans hE) htheta hA =
      CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht := by
  apply eq_of_two_generators_and_kernel
    (ExtensionGaloisCocycleAction.lineAction N K (hKE.trans hE)) _ _
    (by
      intro sigma delta
      exact CyclicNormExtensionReturns.returnLine_mul N theta X K
        (hKE.trans hE) htheta hA sigma delta)
    (by
      intro sigma delta
      exact CyclotomicKummerCocycle.line_mul hg K (hKE.trans hE) t ht sigma delta)
    (CyclicNormGaloisRestriction.restriction K E hKE hE) tau2 tau3 hgen
  · exact CyclotomicKummerCocycle.line_unique hg K (hKE.trans hE) t ht tau2 _ h2
  · exact CyclotomicKummerCocycle.line_unique hg K (hKE.trans hE) t ht tau3 _ h3
  · intro sigma hsigma
    have hfix :=
      (CyclicNormGaloisRestriction.restriction_eq_one_iff K E hKE hE sigma).mp hsigma
    rw [CyclicNormExtensionReturns.returnLine_eq_one_of_fixed N theta X K
      (hKE.trans hE) htheta hA sigma (fun x hx => hfix x (hX hx)),
      CyclicNormMatchingReturns.kummer_line_eq_one_of_fixed N K E hKE hE hg t ht sigma htE hfix]
end OriginalReturns

end Feit.CyclicNormTwoGeneratorMatchingR51
