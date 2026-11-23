import Feit.E7MixedLowerCoverBaseR49

/-! Construct the original lower line on the finite central cover from the
literal cyclic quotient, twisted B-line and nonsplit generator power.
No lower-extension or projective-factor conclusion is assumed. -/
noncomputable section
namespace Feit.E7MixedLowerCoverCyclicR49
open CentralCocycleExtension E7MixedLowerCoverBaseR49

variable {A Z K : Type*} [Group A] [CommGroup Z] [CommGroup K]
  (N : Subgroup A) [N.Normal] (alpha : NormalizedCentralCocycle (A ⧸ N) Z)
  (B : Subgroup A) [B.Normal] (h : A)

theorem quotient_order :
    orderOf (QuotientGroup.mk' (Base N alpha B) (lift N alpha h)) =
      orderOf (QuotientGroup.mk' B h) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro k
  constructor
  · intro hk
    have hb : (lift N alpha h)^k ∈ Base N alpha B := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (Base N alpha B) ((lift N alpha h)^k) = 1
      simpa only [map_pow] using hk
    have he : ((lift N alpha h)^k).base = h^k := by
      exact (map_pow (projection N alpha) (lift N alpha h) k)
    have hmem : h^k ∈ B := by simpa only [mem_lower,he] using hb
    have heq : QuotientGroup.mk' B (h^k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    simpa only [map_pow] using heq
  · intro hk
    have hmem : h^k ∈ B := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' B (h^k) = 1
      simpa only [map_pow] using hk
    have hb : (lift N alpha h)^k ∈ Base N alpha B := by
      change ((lift N alpha h)^k).base ∈ B
      have he := map_pow (projection N alpha) (lift N alpha h) k
      change ((lift N alpha h)^k).base = h^k at he
      rwa [he]
    have heq : QuotientGroup.mk' (Base N alpha B) ((lift N alpha h)^k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hb
    simpa only [map_pow] using heq

theorem quotient_generator
    (hgen : Subgroup.zpowers (QuotientGroup.mk' B h) = ⊤) :
    Subgroup.zpowers (QuotientGroup.mk' (Base N alpha B) (lift N alpha h)) = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Base N alpha B) q
  have hx : QuotientGroup.mk' B x.base ∈ Subgroup.zpowers (QuotientGroup.mk' B h) := by
    rw [hgen];trivial
  obtain ⟨z,hz⟩ := hx
  change QuotientGroup.mk' B h ^ z = QuotientGroup.mk' B x.base at hz
  have hb : x * ((lift N alpha h)^z)⁻¹ ∈ Base N alpha B := by
    change (x * ((lift N alpha h)^z)⁻¹).base ∈ B
    have he := map_mul (projection N alpha) x (((lift N alpha h)^z)⁻¹)
    simp only [map_inv,map_zpow,projection_apply] at he
    rw [he]
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' B (x.base * (h^z)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,← hz,mul_inv_cancel]
  have heq : QuotientGroup.mk' (Base N alpha B) (x * ((lift N alpha h)^z)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hb
  rw [map_mul,map_inv,map_zpow] at heq
  have hxq := eq_of_mul_inv_eq_one heq
  exact Subgroup.mem_zpowers_iff.mpr ⟨z,hxq.symm⟩

variable (iota : Z →* K) (beta : B →* K)
  (hzero : ∀ b : B, ∀ a : A,
    alpha (QuotientGroup.mk' N b.val) (QuotientGroup.mk' N a) = 1)
  (lambda : A →* Z)
  (hleft : ∀ b : B, alpha (QuotientGroup.mk' N h) (QuotientGroup.mk' N b.val) = lambda b.val)
  (hright : ∀ a : A, alpha (QuotientGroup.mk' N a) (QuotientGroup.mk' N h) = 1)

include hleft hright in
theorem exists_cover_line
    (htwist : ∀ b : B,
      beta (conjugationAction B h b) = (iota (lambda b.val))⁻¹ * beta b)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' B h) = ⊤)
    (omega : K)
    (hpower : omega ^ orderOf (QuotientGroup.mk' B h) =
      beta (CyclicQuotientActionExtension.powerElement B h)) :
    ∃ Y : Extension N alpha →* K,
      (∀ x : Base N alpha B,
        Y x.val = baseLine N alpha B iota beta hzero x) ∧
      Y (lift N alpha h) = omega := by
  let bline := baseLine N alpha B iota beta hzero
  have hc : bline.comp (conjugationAction (Base N alpha B) (lift N alpha h)).toMonoidHom =
      (MulAut.conj omega).toMonoidHom.comp bline := by
    ext x
    change bline (conjugationAction (Base N alpha B) (lift N alpha h) x) =
      omega*bline x*omega⁻¹
    rw [baseLine_invariant N alpha B iota beta hzero h lambda hleft hright htwist]
    simp [bline,mul_comm,mul_assoc]
  have hp : omega ^ orderOf (QuotientGroup.mk' (Base N alpha B) (lift N alpha h)) =
      bline (CyclicQuotientActionExtension.powerElement (Base N alpha B) (lift N alpha h)) := by
    rw [quotient_order N alpha B h,hpower]
    change beta (CyclicQuotientActionExtension.powerElement B h) =
      iota (((lift N alpha h)^orderOf (QuotientGroup.mk' (Base N alpha B) (lift N alpha h))).scalar) *
      beta ⟨((lift N alpha h)^orderOf (QuotientGroup.mk' (Base N alpha B) (lift N alpha h))).base,_⟩
    simp only [quotient_order N alpha B h,lift_pow N alpha h hright,map_one,one_mul]
    rfl
  let Y := CyclicQuotientActionExtension.extend (Base N alpha B) (lift N alpha h)
    bline omega hc (quotient_generator N alpha B h hgen) hp
  refine ⟨Y,?_,?_⟩
  · intro x
    exact CyclicQuotientActionExtension.extend_subgroup _ _ _ _ _ _ _ x
  · exact CyclicQuotientActionExtension.extend_generator _ _ _ _ _ _ _

#check quotient_order
#check quotient_generator
#check exists_cover_line
end Feit.E7MixedLowerCoverCyclicR49
