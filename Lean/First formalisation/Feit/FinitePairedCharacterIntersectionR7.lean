import Feit.FinitePairedFieldQuotientR7
import Feit.SelectorStabilizerGeometryR2

/-! The literal character-stabilizer intersection with SAME corrected finite
B0. Its field image may be smaller than that of B0. No A=NB or full-image
surjectivity is assumed or concluded in this local quotient step. -/
noncomputable section
namespace Feit.FinitePairedCharacterIntersectionR7
open EmbeddedAutomorphismPairsR7 FinitePairedWordGroupsR7 FinitePairedFieldQuotientR7
variable {G Q : Type*} {H : Type} [Group G] [Group H] [Group Q] (j : H→*G)

def B (chi : Irr H) (M : Subgroup G) (a t : pairs j) (v w : H) : Subgroup (MulAut H) :=
  SelectorStabilizerGeometryR2.automorphisms chi⊓B0 j M a t v w

def B1 (chi : Irr H) (M : Subgroup G) (t : pairs j) (w : H) : Subgroup (MulAut H) :=
  SelectorStabilizerGeometryR2.automorphisms chi⊓B00 j M t w

theorem B_mem_iff (chi : Irr H) (M : Subgroup G) (a t : pairs j) (v w : H) (b : MulAut H) :
    b∈B j chi M a t v w ↔ Irr.automorphism b chi=chi ∧ b∈B0 j M a t v w := Iff.rfl

theorem inner_le_B (chi : Irr H) (M : Subgroup G) (a t : pairs j) (v w : H) :
    inner j M≤B j chi M a t v w := by
  refine le_inf ?_ (le_trans le_sup_left le_sup_left)
  rintro b ⟨u,hu,rfl⟩
  exact SelectorStabilizerGeometryR2.inner_le_automorphisms chi ⟨u,rfl⟩

variable (hj : Function.Injective j) (M : Subgroup G) (a t r : pairs j) (v w : H)
  (hr0 : finiteAction j r=1)
  (ht : ∀x,(MulAut.conj (j w)*algebraic j t) x∈M ↔ x∈M)
  (hr : ∀x,algebraic j r x∈M ↔ x∈M)
  (hA : (⟨j v,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r (j w)) : Set _))
  (pi : MulAut H→*Q) (hinner : ∀u : H,pi (MulAut.conj u)=1)
  (hpiT : pi (finiteAction j t)=1) (k : ℕ) (horder : orderOf (pi (finiteAction j a))=k)
  (hp : (⟨j v,a⟩ : Extension j)^k∈PairedSourceExtensionR7.B00 j M t r (j w))

include hj hr0 ht hr hA hinner hpiT horder hp in
theorem kernel_intersection : B0 j M a t v w⊓pi.ker=B00 j M t w := by
  have hn := field_normalizes j hj M a t r v w hr0 ht hr hA
  have hzero := middle_le_kernel j pi hinner M t w hpiT
  have hpow := power_mem j hj M a t r v w hr0 ht hr k hp
  have ho : orderOf (pi (MulAut.conj v*finiteAction j a))=k := by
    rw [map_mul,hinner,one_mul]
    exact horder
  have hk := actual_kernel j M a t v w pi hn hzero k ho hpow
  ext x
  constructor
  · rintro ⟨hx,hp⟩
    have hmem : (⟨x,hx⟩ : B0 j M a t v w)∈(pi.comp (B0 j M a t v w).subtype).ker := hp
    rw [hk] at hmem
    exact hmem
  · intro hx
    exact ⟨(show B00 j M t w≤B0 j M a t v w from le_sup_left) hx,hzero hx⟩

include hj hr0 ht hr hA hinner hpiT horder hp in
theorem character_quotient (chi : Irr H) :
    ∃hN : ((B1 j chi M t w).subgroupOf (B j chi M a t v w)).Normal,
      letI := hN
      Nonempty ((B j chi M a t v w ⧸ (B1 j chi M t w).subgroupOf (B j chi M a t v w))≃*
        (B j chi M a t v w).map pi) := by
  have hker := kernel_intersection j hj M a t r v w hr0 ht hr hA pi hinner hpiT k horder hp
  let f : B j chi M a t v w→*Q := pi.comp (B j chi M a t v w).subtype
  have hk : f.ker=(B1 j chi M t w).subgroupOf (B j chi M a t v w) := by
    ext x
    change pi x.val=1 ↔ x.val∈SelectorStabilizerGeometryR2.automorphisms chi ∧ x.val∈B00 j M t w
    constructor
    · intro hx
      refine ⟨x.property.1,?_⟩
      rw [←hker]
      exact ⟨x.property.2,hx⟩
    · intro hx
      have hm : x.val∈B0 j M a t v w⊓pi.ker := by rw [hker]; exact hx.2
      exact hm.2
  have hN : ((B1 j chi M t w).subgroupOf (B j chi M a t v w)).Normal := by
    rw [←hk]
    infer_instance
  refine ⟨hN,?_⟩
  letI := hN
  have hrange : f.range=(B j chi M a t v w).map pi := by
    change (pi.comp (B j chi M a t v w).subtype).range=_
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange))⟩

end Feit.FinitePairedCharacterIntersectionR7
