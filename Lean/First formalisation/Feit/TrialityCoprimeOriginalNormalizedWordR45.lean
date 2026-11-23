import Feit.GroupSchemeLeviExactNormNormalizationR36

/-! The original prime-to-three normalization produces the SAME finite
pair-normalizer word used by the T2 complement. The retained exact ordered
norm theorem constructs b,h; this caller puts its rational b back into the
original Levi, proves membership in P, and proves the finite word's period
and exact quotient order. No split-word, norm-one or rational-correction
conclusion is supplied. The original P/word/Levi-intersection interpretation
and bare positive root are still the precise geometric source obligations.
Lang/norm theory is reused without reconstruction. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityCoprimeOriginalNormalizedWordR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open CyclicAutomorphismAmbient LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  (L G : Grp (Over (Spec (CommRingCat.of k))))

theorem exists_original_corrected_word
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : L ⟶ G) [Mono i.hom.hom]
    (tauL FL : End L) (sigma F : End G)
    (hDomainL : FiniteModelSteinbergR11.Domain K k L FL)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hroot : sigma^m=F) (y0 : fixedPoints k F)
    (htau : tauL ≫ i=i ≫ (innerEnd k G y0.val * sigma))
    (hF : FL ≫ i=i ≫ F) :
    let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    ∀ (P : Subgroup (Ambient a0)),
      (⟨y0,generatorAut a0⟩ : Ambient a0)∈P →
      (∀ z : fixedPoints k F, (SemidirectProduct.inl z : Ambient a0)∈P →
        z∈(fixedMap k i FL F hF).range) →
      (∀ b : fixedPoints k FL,
        (SemidirectProduct.inl (fixedMap k i FL F hF b) : Ambient a0)∈P) →
      orderOf a0=m →
      ∃ (b : fixedPoints k FL) (h : fixedPoints k F) (w : Ambient a0),
        w=(⟨fixedMap k i FL F hF b*y0,generatorAut a0⟩ : Ambient a0) ∧
        w∈P ∧ w^m=1 ∧ orderOf w=m ∧
        QuotientGroup.mk' (normal a0) w=generator a0 ∧
        (innerEnd k L b.val*tauL)^m=FL ∧
        (innerEnd k G (pointMap k i b.val*y0.val)*sigma)^m=F ∧
        twistedProduct (pointEnd k sigma) (pointMap k i b.val*y0.val) m=1 ∧
        h.val⁻¹*pointEnd k sigma h.val=pointMap k i b.val*y0.val ∧
        (GroupSchemeImageNormalizerR8.innerHom k G h.val).symm.conj sigma=
          innerEnd k G (pointMap k i b.val*y0.val)*sigma := by
  let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
  change ∀ P : Subgroup (Ambient a0), _
  intro P hword hnormal hlevi haorder
  obtain ⟨y,b,h,hnorm,hb,hbfix,hpL,hpG,hone,hLangh,hfix,hconj⟩ :=
    GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
      K k L G hLang i tauL FL sigma F hDomainL hDomainG m hroot y0 htau hF
      P hword hnormal
  let bL : fixedPoints k FL := ⟨b,hbfix⟩
  let hG : fixedPoints k F := ⟨h,hfix⟩
  let z : fixedPoints k F := fixedMap k i FL F hF bL*y0
  let w : Ambient a0 := ⟨z,generatorAut a0⟩
  have hwprod : w=SemidirectProduct.inl (fixedMap k i FL F hF bL)*
      (⟨y0,generatorAut a0⟩ : Ambient a0) := by
    apply SemidirectProduct.ext
    · change z=fixedMap k i FL F hF bL*(1 : MulAut (fixedPoints k F)) y0
      rw [MulAut.one_apply]
    · change generatorAut a0=1*generatorAut a0
      rw [one_mul]
  have hwP : w∈P := by
    rw [hwprod]
    exact P.mul_mem (hlevi bL) hword
  have hwperiod : w^m=1 := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      have hh := semidirect_power_left (pointEnd k sigma) (Subgroup.zpowers a0).subtype
        (inclusion k F) (generatorAut a0) (by intro n; rfl) z m
      exact hh.trans hone
    · change (SemidirectProduct.rightHom : Ambient a0 →* Subgroup.zpowers a0) (w^m)=1
      rw [map_pow]
      apply Subtype.ext
      exact fixedAut_power k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG m hroot
  have hwquotient : QuotientGroup.mk' (normal a0) w=generator a0 := by
    apply (quotientEquiv a0).injective
    rw [quotientEquiv_mk,quotientEquiv_generator]
  have hoq : orderOf (QuotientGroup.mk' (normal a0) w)=m := by
    rw [hwquotient,generator_order,haorder]
  have hworder : orderOf w=m := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one hwperiod) (by
      have hh := orderOf_map_dvd (QuotientGroup.mk' (normal a0)) w
      rwa [hoq] at hh)
  exact ⟨bL,hG,w,rfl,hwP,hwperiod,hworder,hwquotient,hpL,hpG,hone,hLangh,hconj⟩

end Feit.TrialityCoprimeOriginalNormalizedWordR45
