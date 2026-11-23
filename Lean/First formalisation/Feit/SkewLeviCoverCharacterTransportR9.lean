import Feit.SkewLeviFiberCoverRestrictionR9
import Feit.VirtualCentralizerTheorem

/-! Character hypotheses on the actual generated cover are derived from
invariance under the original lower subgroup, inner invariance of actual
characters, and the literal normal/lower coordinate equivalences. -/
noncomputable section
namespace Feit.SkewLeviCoverCharacterTransportR9
variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal]
local notation "A0" => SkewLeviFiberCoverRestrictionR9.cover N B
local notation "N0" => SkewLeviFiberCoverRestrictionR9.normal N B
local notation "B0" => SkewLeviFiberCoverRestrictionR9.lower N B
local notation "eN" => SkewLeviFiberCoverRestrictionR9.normalEquiv N B
local notation "eM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv N B

def lowerEquiv : B0 ≃* B := Subgroup.subgroupOfEquivOfLe le_sup_right

theorem normal_conjugation (a : A0) (n : N0) :
    eN (conjugationAction N0 a n)=conjugationAction N a.val (eN n) := rfl

theorem lower_conjugation (b : B0) (m : (N0).subgroupOf B0) :
    eM (conjugationAction ((N0).subgroupOf B0) b m)=
      conjugationAction (N.subgroupOf B) (lowerEquiv N B b) (eM m) := rfl

theorem proper (hproper : N ⊓ B < N) : N0 ⊓ B0 < N0 := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro he
  apply hproper.ne
  apply le_antisymm inf_le_left
  intro n hn
  have hh : (⟨n,Subgroup.mem_sup_left hn⟩ : A0) ∈ N0 ⊓ B0 := by
    rw [he]
    exact hn
  exact ⟨hn,hh.2⟩

/-- Only B-invariance is needed: the entire generated cover is N times B,
and the actual irreducible character is already invariant under inner N. -/
theorem upper_invariant (chi : Irr N)
    (hB : ∀ b : B, ∀ n : N, chi (conjugationAction N b.val n)=chi n)
    (a : A0) (n : N0) :
    VirtualFiberProduct.pullbackIrr eN chi (conjugationAction N0 a n)=
      VirtualFiberProduct.pullbackIrr eN chi n := by
  simp only [VirtualFiberProduct.pullbackIrr_apply,normal_conjugation]
  obtain ⟨u,hu,b,hb,he⟩ := Subgroup.mem_sup_of_normal_left.mp a.property
  rw [←he,map_mul]
  change chi ((⟨u,hu⟩ : N)*conjugationAction N b (eN n)*(⟨u,hu⟩ : N)⁻¹)=chi (eN n)
  rw [Irr.apply_conj]
  exact hB ⟨b,hb⟩ (eN n)

theorem lower_invariant (beta : Irr (N.subgroupOf B))
    (hB : ∀ b : B, ∀ m : N.subgroupOf B,
      beta (conjugationAction (N.subgroupOf B) b m)=beta m)
    (b : B0) (m : (N0).subgroupOf B0) :
    VirtualFiberProduct.pullbackIrr eM beta (conjugationAction ((N0).subgroupOf B0) b m)=
      VirtualFiberProduct.pullbackIrr eM beta m := by
  simp only [VirtualFiberProduct.pullbackIrr_apply,lower_conjugation]
  exact hB (lowerEquiv N B b) (eM m)

theorem fields (chi : Irr N) (beta : Irr (N.subgroupOf B))
    (hfields : chi.field ≤ beta.field) :
    (VirtualFiberProduct.pullbackIrr eN chi).field ≤
      (VirtualFiberProduct.pullbackIrr eM beta).field := by
  simpa only [VirtualCentralizer.pullbackIrr_field] using hfields

end Feit.SkewLeviCoverCharacterTransportR9
