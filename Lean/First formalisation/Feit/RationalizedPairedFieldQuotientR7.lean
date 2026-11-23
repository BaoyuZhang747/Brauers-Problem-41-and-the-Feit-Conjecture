import Feit.FinitePairedFieldQuotientR7
import Feit.LeftNormalizerPowerR7

/-! The actual finite corrected-action quotient after the proved LEFT-M
rationalizations. Full algebraic powers are retained before finite restriction;
no rationality of the LEFT multipliers is needed or asserted. -/
noncomputable section
namespace Feit.RationalizedPairedFieldQuotientR7
open EmbeddedAutomorphismPairsR7 FinitePairedWordGroupsR7
variable {G H Q : Type*} [Group G] [Group H] [Group Q] (j : H→*G)

theorem quotient_equiv (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : G) (l m : M) (v w : H)
    (hv : j v=l.val*y) (hw : j w=m.val*z) (hr0 : finiteAction j r=1)
    (ht : ∀x,(MulAut.conj (j w)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M)
    (hA : (⟨y,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r z) : Set _))
    (pi : MulAut H→*Q) (hinner : ∀v : H,pi (MulAut.conj v)=1)
    (hpiT : pi (finiteAction j t)=1) (k : ℕ) (horder : orderOf (pi (finiteAction j a))=k)
    (hp : (⟨y,a⟩ : Extension j)^k∈PairedSourceExtensionR7.B00 j M t r z) :
    ∃hN : ((B00 j M t w).subgroupOf (B0 j M a t v w)).Normal,
      letI := hN
      Nonempty ((B0 j M a t v w ⧸ (B00 j M t w).subgroupOf (B0 j M a t v w))≃*
        Subgroup.zpowers (pi (finiteAction j a))) := by
  have hc : PairedSourceExtensionR7.B00 j M t r (j w)=PairedSourceExtensionR7.B00 j M t r z := by
    rw [hw,PairedLeftCorrectionR7.B00_eq j M t r m.val z m.property]
  have hl : (SemidirectProduct.inl l.val : Extension j)∈PairedSourceExtensionR7.B00 j M t r z :=
    TwoStepWordExtensionR7.le_middle _ _ _ ⟨l.val,l.property,rfl⟩
  have hAn : (⟨j v,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r (j w)) : Set _) := by
    have hh : (SemidirectProduct.inl l.val : Extension j)*(⟨y,a⟩ : Extension j)∈
        Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r z) : Set (Extension j)) :=
      (Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r z) : Set (Extension j))).mul_mem
        ((PairedSourceExtensionR7.B00 j M t r z).le_normalizer hl) hA
    rw [hc,hv,PairedLeftCorrectionR7.element_left]
    exact hh
  have hpn : (⟨j v,a⟩ : Extension j)^k∈PairedSourceExtensionR7.B00 j M t r (j w) := by
    rw [hc,hv,PairedLeftCorrectionR7.element_left]
    exact LeftNormalizerPowerR7.power_mem (PairedSourceExtensionR7.B00 j M t r z)
      (⟨y,a⟩ : Extension j) (SemidirectProduct.inl l.val) hl hA k hp
  exact FinitePairedFieldQuotientR7.quotient_equiv j hj M a t r v w hr0 ht hr hAn
    pi hinner hpiT k horder hpn

end Feit.RationalizedPairedFieldQuotientR7
