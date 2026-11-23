import Feit.CyclotomicWreathKernel
import Feit.ComponentMatchedAssembly
import Feit.AmbientWreathAction

/-!
# The actual component preparation supplies every wreath quotient kernel premise

The kernel is formed from the constructed normalized covering map after the
source witness's normal-group identification. Uniform trace and centrality
are derived from the preparation. No kernel or tensor action is postulated.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Feit.CyclotomicWreathKernel
open PermutationWreathProduct

variable {G T N : Type*} [Group G] [Group T] [Group N] {n : ℕ}

/-- The normalized covering map in the actual normal-group coordinates. -/
def normalCover (F : (Fin n → T) →* G) (u : Fin n → MulAut T) (e : N ≃* T) :
    (Fin n → N) →* G :=
  (normalizedCover F u).comp (MonoidHom.piMap (fun _ : Fin n => e.toMonoidHom))

@[simp] theorem normalCover_apply (F : (Fin n → T) →* G) (u : Fin n → MulAut T)
    (e : N ≃* T) (x : Fin n → N) :
    normalCover F u e x = normalizedCover F u (fun i => e (x i)) := rfl

theorem normalCover_surjective (F : (Fin n → T) →* G) (hF : Function.Surjective F)
    (u : Fin n → MulAut T) (e : N ≃* T) : Function.Surjective (normalCover F u e) :=
  (normalizedCover_surjective F hF u).comp (MulEquiv.piCongrRight (fun _ : Fin n => e)).surjective

theorem normalCover_central (F : (Fin n → T) →* G)
    (hc : F.ker ≤ Subgroup.center (Fin n → T)) (u : Fin n → MulAut T) (e : N ≃* T) :
    (normalCover F u e).ker ≤ Subgroup.center (Fin n → N) := by
  intro x hx
  have hz := normalizedCover_kernel_central F hc u hx
  have he := (Subgroup.centerCongr (MulEquiv.piCongrRight (fun _ : Fin n => e)).symm ⟨_, hz⟩).property
  change (MulEquiv.piCongrRight (fun _ : Fin n => e)).symm
    (MulEquiv.piCongrRight (fun _ : Fin n => e) x) ∈ Subgroup.center (Fin n → N) at he
  simpa only [MulEquiv.symm_apply_apply] using he

end Feit.CyclotomicWreathKernel

namespace Feit.ComponentMatchedAssembly.Preparation
open PermutationWreathProduct

variable {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] {n : ℕ}
  {C : UniversalPerfectCentralCover T S} {hna : ∃ x y : S, x * y ≠ y * x}
  {φ : N →* (Fin n → S)} {hc : φ.ker ≤ Subgroup.center N}
  {A : Subgroup (MulAut N)} {θ : OrdinaryIrreducibleCharacter N} {i₀ : Fin n}
  (D : Preparation C hna φ hc A θ i₀)

def normalCover : (Fin n → D.sourcePair.normal) →* N :=
  CyclotomicWreathKernel.normalCover D.cover.projection D.coordinates D.sourcePair.normalEquiv

theorem normalCover_surjective : Function.Surjective D.normalCover :=
  CyclotomicWreathKernel.normalCover_surjective D.cover.projection D.cover.surjective
    D.coordinates D.sourcePair.normalEquiv

theorem normalCover_central : D.normalCover.ker ≤ Subgroup.center (Fin n → D.sourcePair.normal) :=
  CyclotomicWreathKernel.normalCover_central D.cover.projection D.cover.central_kernel
    D.coordinates D.sourcePair.normalEquiv

/-- The subgroup used in the actual ambient wreath quotient. -/
def embeddedKernel : Subgroup (CyclotomicWreathMatchedPair.wreathGroup (Ω := D.sourcePair.ambient) n) :=
  CyclotomicWreathKernel.embeddedKernel n D.normalCover

variable (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)

include hθ in
theorem normalCover_trace (x : Fin n → D.sourcePair.normal) :
    θ.character (D.normalCover x) =
      ∏ i, (D.baseCharacter.pullbackOfEquiv D.sourcePair.normalEquiv).character (x i) :=
  D.uniform_trace hθ (fun i => D.sourcePair.normalEquiv (x i))

variable (hfaithful : Function.Injective θ.centralCharacter)

include hθ hfaithful in
theorem embeddedKernel_normal : D.embeddedKernel.Normal :=
  CyclotomicWreathKernel.embeddedKernel_normal D.sourcePair.pair n D.normalCover
    D.normalCover_surjective D.normalCover_central θ hfaithful (D.normalCover_trace hθ)

theorem embeddedKernel_le_base :
    D.embeddedKernel ≤ CyclotomicWreathMatchedPair.normalSubgroup (N := D.sourcePair.normal) n :=
  CyclotomicWreathKernel.embeddedKernel_le_base n D.normalCover

include hθ hfaithful in
theorem embeddedKernel_le_centralizer :
    D.embeddedKernel ≤ CyclotomicWreathMatchedPair.centralizer (N := D.sourcePair.normal) n :=
  CyclotomicWreathKernel.embeddedKernel_le_centralizer D.sourcePair.pair n D.normalCover
    D.normalCover_surjective D.normalCover_central θ hfaithful (D.normalCover_trace hθ)

include hθ hfaithful in
theorem embeddedKernel_le_lower :
    D.embeddedKernel ≤ CyclotomicWreathMatchedPair.lowerSubgroup (H := D.sourcePair.lower) n :=
  CyclotomicWreathKernel.embeddedKernel_le_lower D.sourcePair.pair n D.normalCover
    D.normalCover_surjective D.normalCover_central θ hfaithful (D.normalCover_trace hθ)

include hθ hfaithful in
theorem embeddedKernel_le_upper_kernel :
    D.embeddedKernel ≤ (CyclotomicWreathMatchedPair.upper D.sourcePair.pair n).ker :=
  CyclotomicWreathKernel.embeddedKernel_le_upper_kernel D.sourcePair.pair n D.normalCover
    D.normalCover_surjective D.normalCover_central θ hfaithful (D.normalCover_trace hθ)

include hθ hfaithful in
theorem embeddedKernel_le_lower_kernel :
    D.embeddedKernel.subgroupOf (CyclotomicWreathMatchedPair.lowerSubgroup (H := D.sourcePair.lower) n) ≤
      (CyclotomicWreathMatchedPair.lower D.sourcePair.pair n).ker :=
  CyclotomicWreathKernel.embeddedKernel_le_lower_kernel D.sourcePair.pair n D.normalCover
    D.normalCover_surjective D.normalCover_central θ hfaithful (D.normalCover_trace hθ)

/-- The same embedded kernel acts trivially on the original product coordinates. -/
theorem embeddedKernel_le_ambientAction_kernel :
    D.embeddedKernel ≤ (D.sourcePair.ambientWreathAction (Fin n)).ker := by
  rintro x ⟨g, hg, rfl⟩
  change D.sourcePair.ambientWreathAction (Fin n)
    (baseEmbedding (fun i => (g i : D.sourcePair.ambient))) = 1
  rw [CyclotomicMatchedPairRealization.ambientWreathAction_base]
  have hz := D.normalCover_central hg
  apply PermutationWreathProduct.ext
  · funext i
    change MulAut.conj (D.sourcePair.normalEquiv (g i)) = 1
    apply MulEquiv.ext
    intro t
    have hzi := (Subgroup.centerCongr D.sourcePair.normalEquiv
      (centerPiCoordinate (fun _ : Fin n => D.sourcePair.normal) i ⟨g, hz⟩)).property
    change D.sourcePair.normalEquiv (g i) ∈ Subgroup.center T at hzi
    change D.sourcePair.normalEquiv (g i) * t * (D.sourcePair.normalEquiv (g i))⁻¹ = t
    rw [← Subgroup.mem_center_iff.mp hzi t, mul_inv_cancel_right]
  · rfl

end Feit.ComponentMatchedAssembly.Preparation
