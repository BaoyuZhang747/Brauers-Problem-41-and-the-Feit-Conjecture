import Feit.EvenDOriginalCharacterRootR50
import Feit.EvenDOriginalOneGraphSelectedLeviR48

/-! The SAME corrected cyclic actor on the actual Levi. Pair membership
and the rational conjugator are intermediate outputs of CharacterRoot,
not cited source outcomes. Restrict the whole cyclic subgroup canonically,
derive its series stability and original upper-character fixation, and
derive the full-stabilizer normal form from the original all-automorphism
normal form and exact selected outer subgroup. Reuse the existing unique
signed-preimage consumer for beta and the matched conclusion. Actual
parameter, positive Lang, stable-parabolic and DL applications stay open. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCyclicLeviActorR50
open E6O7AlgebraicSeriesPairR45 SelectorStabilizerGeometryR2
open EvenDOriginalBranchEmbeddingR46

variable {S X : Type} [Group S] [MulAction (MulAut S) X]
  (x : X) (M : Subgroup S)
  (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
  (series : Set (Irr M)) (sigma : MulAut S)
  (hsigma : sigma∈pairStabilizer x lower series)

def cyclicToLevi : Subgroup.zpowers sigma →* MulAction.stabilizer (MulAut S) x :=
  Subgroup.inclusion ((Subgroup.zpowers_le.mpr hsigma).trans
    (pair_le_levi x lower series))

def cyclicLower : Subgroup.zpowers sigma →* MulAut M :=
  lower.comp (cyclicToLevi x M lower series sigma hsigma)

theorem cyclicLower_apply
    (hLower : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ m : M, (lower a m : S)=a.val m)
    (z : Subgroup.zpowers sigma) (m : M) :
    (cyclicLower x M lower series sigma hsigma z m : S)=z.val m :=
  hLower _ m

theorem cyclicLower_series [Finite S] (z : Subgroup.zpowers sigma) (beta : Irr M)
    (hbeta : beta∈series) :
    Irr.domainConjugate (cyclicLower x M lower series sigma hsigma z) beta∈series := by
  have hz : (z⁻¹).val∈pairStabilizer x lower series :=
    (Subgroup.zpowers_le.mpr hsigma) (z⁻¹).property
  obtain ⟨ha,ht⟩ := (mem_pair_iff x lower series _).mp hz
  have hm := (ht beta).mp hbeta
  have hb : lower ⟨(z⁻¹).val,ha⟩=
      (cyclicLower x M lower series sigma hsigma z)⁻¹ := by
    change cyclicLower x M lower series sigma hsigma (z⁻¹)=_
    exact map_inv _ z
  rw [hb] at hm
  have he : Irr.automorphism
      (cyclicLower x M lower series sigma hsigma z)⁻¹ beta =
      Irr.domainConjugate (cyclicLower x M lower series sigma hsigma z) beta := by
    apply Irr.ext
    intro m
    rw [Irr.automorphism_apply,Irr.domainConjugate_apply] <;> rfl
  exact he ▸ hm

theorem corrected_cyclic_full
    {O : Type} [Group O] (rho : O →* MulAut S) (chi : Irr S)
    (hNormalForm : ∀ a : MulAut S, ∃ n : S, ∃ o : O,
      a=MulAut.conj n*rho o)
    (phi : MulAut S)
    (hSelected : ((automorphisms chi).comap rho).map rho=Subgroup.zpowers phi)
    (u : S) (hConj : MulAut.conj u*phi*(MulAut.conj u)⁻¹=sigma) :
    ∀ a : fullAmbient chi, ∃ n : S, ∃ z : Subgroup.zpowers sigma,
      a.val=MulAut.conj n*z.val := by
  intro a
  obtain ⟨n,o,ha⟩ := hNormalForm a.val
  have ho : rho o∈automorphisms chi := by
    have h := (automorphisms chi).mul_mem
      ((automorphisms chi).inv_mem (inner_le_automorphisms chi ⟨n,rfl⟩)) a.property
    rw [ha,inv_mul_cancel_left] at h
    exact h
  have hp : rho o∈Subgroup.zpowers phi := by
    rw [←hSelected]
    exact ⟨o,ho,rfl⟩
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hp
  have hpower : MulAut.conj u*phi^k*(MulAut.conj u)⁻¹=sigma^k := by
    have hh := map_zpow (MulAut.conj (MulAut.conj u)) phi k
    change MulAut.conj u*phi^k*(MulAut.conj u)⁻¹=
      (MulAut.conj u*phi*(MulAut.conj u)⁻¹)^k at hh
    simpa only [hConj] using hh
  refine ⟨n*u⁻¹*((sigma^k) u),⟨sigma^k,Subgroup.zpow_mem_zpowers sigma k⟩,?_⟩
  change a.val=MulAut.conj (n*u⁻¹*((sigma^k) u))*(sigma^k)
  rw [ha,←hk,map_mul,map_mul,map_inv,
    ←EvenDOriginalCorrectedActorR49.conjugate_inner (sigma^k) u]
  rw [←hpower]
  group

local instance [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective

local instance [Finite S] : Finite (S ⋊[(Subgroup.zpowers sigma).subtype]
    Subgroup.zpowers sigma) :=
  Finite.of_equiv (S × Subgroup.zpowers sigma) SemidirectProduct.equivProd.symm

/-- Existing original selected-beta consumer at the constructed SAME cyclic
Levi action. No lower-character fixation or full-stabilizer outcome is input. -/
theorem original_corrected_cyclic_selected_Levi [Finite S]
    (hLower : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ m : M, (lower a m : S)=a.val m)
    {O : Type} [Group O] (rho : O →* MulAut S) (chi : Irr S)
    (hNormalForm : ∀ a : MulAut S, ∃ n : S, ∃ o : O,
      a=MulAut.conj n*rho o)
    (phi : MulAut S)
    (hSelected : ((automorphisms chi).comap rho).map rho=Subgroup.zpowers phi)
    (u c : S) (hConj : MulAut.conj u*phi*(MulAut.conj u)⁻¹=sigma)
    (hCorrection : sigma=MulAut.conj c*phi)
    (houter : ∀ z : Subgroup.zpowers sigma,
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (sign : ℕ)
    (hUnique : ∃! beta : Irr M, beta∈series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ))
    (hCovariance : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ beta, beta∈series → ∀ n,
      R (Irr.domainConjugate (lower a) beta).closureValue n=
        R beta.closureValue (a.val n))
    (hGalois : ∀ beta, beta∈series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n=tau (R beta.closureValue n))
    (geometry : ∀ beta : Irr M, beta∈series →
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) →
      EvenDOriginalPreimageSourceR48.Source
        (EvenDOriginalAmbientFibreR44.normal (Subgroup.zpowers sigma).subtype)
        (EvenDOriginalAmbientFibreR44.lower (Subgroup.zpowers sigma).subtype M
          (cyclicLower x M lower series sigma hsigma)
          (cyclicLower_apply x M lower series sigma hsigma hLower)) ⊤
        (EvenDOriginalVirtualMatchedR44.upper (Subgroup.zpowers sigma).subtype chi)
        (EvenDOriginalVirtualMatchedR44.lowerCharacter
          (Subgroup.zpowers sigma).subtype M
          (cyclicLower x M lower series sigma hsigma)
          (cyclicLower_apply x M lower series sigma hsigma hLower) beta))
    (hproper : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ beta : Irr M, beta∈series ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) ∧
      chi.field≤beta.field ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ eM : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(eM m).val,(eM m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (eM m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  have hphi : Irr.automorphism phi chi=chi := by
    have hp : phi∈((automorphisms chi).comap rho).map rho := by
      rw [hSelected]
      exact Subgroup.mem_zpowers phi
    obtain ⟨o,ho,he⟩ := hp
    exact he ▸ ho
  have hs : Irr.automorphism sigma chi=chi := by
    rw [hCorrection,EvenDOriginalCorrectedActorR49.corrected_character_action]
    exact hphi
  have hchi (z : Subgroup.zpowers sigma) (n : S) : chi (z.val n)=chi n :=
    (Irr.automorphism_eq_self_iff _ chi).mp
      ((Subgroup.zpowers_le.mpr (show sigma∈automorphisms chi from hs)) z.property) n
  exact EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi
    (Subgroup.zpowers sigma).subtype M
    (cyclicLower x M lower series sigma hsigma)
    (cyclicLower_apply x M lower series sigma hsigma hLower)
    chi R series sign hUnique
    (cyclicLower_series x M lower series sigma hsigma)
    (fun z beta hb n => hCovariance (cyclicToLevi x M lower series sigma hsigma z)
      beta hb n) hGalois geometry hproper hcentre houter hchi
    (corrected_cyclic_full sigma rho chi hNormalForm phi hSelected u hConj) hBrauer

set_option pp.maxSteps 20000 in
#check cyclicToLevi
set_option pp.maxSteps 20000 in
#check cyclicLower
set_option pp.maxSteps 20000 in
#check cyclicLower_apply
set_option pp.maxSteps 20000 in
#check cyclicLower_series
set_option pp.maxSteps 20000 in
#check corrected_cyclic_full
set_option pp.maxSteps 20000 in
#check original_corrected_cyclic_selected_Levi
end Feit.EvenDOriginalCyclicLeviActorR50
