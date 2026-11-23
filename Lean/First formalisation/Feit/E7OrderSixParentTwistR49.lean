import Feit.CyclicExtensionTorsor
import Feit.CharacterTransport

/-! The original index-two parent and its field pullback determine their
actual quotient line. The line, its order-two values, and its field invariance
are deductions, not source inputs. The final original Jordan caller must still
supply the same parent restriction and the already proved nonfixity. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixParentTwistR49

variable {H : Type} [Group H] [Finite H]
  (N : Subgroup H) [N.Normal] (hindex : Nat.card (H ⧸ N)=2)
  (phi : MulAut H) (phiN : MulAut N)
  (hphi : ∀ n : N, phi (n : H)=(phiN n : H))

include hphi in
private theorem preserves_normal (g : H) : phi g ∈ N ↔ g ∈ N := by
  constructor
  · intro hg
    let n : N := ⟨phi g,hg⟩
    have he : phi ((phiN.symm n : N) : H)=phi g := by
      rw [hphi,phiN.apply_symm_apply]
    have hx := phi.injective he
    exact hx ▸ (phiN.symm n).property
  · intro hg
    change phi ((⟨g,hg⟩ : N) : H) ∈ N
    rw [hphi]
    exact (phiN ⟨g,hg⟩).property

include hindex hphi in
private theorem quotient_fixed (g : H) :
    QuotientGroup.mk' N (phi g)=QuotientGroup.mk' N g := by
  let q := QuotientGroup.mk' N
  by_cases hg : q g=1
  · have hn := (QuotientGroup.eq_one_iff g).mp hg
    have hp := (preserves_normal N phi phiN hphi g).mpr hn
    exact ((QuotientGroup.eq_one_iff (phi g)).mpr hp).trans hg.symm
  · have hp : q (phi g)≠1 := by
      intro he
      exact hg ((QuotientGroup.eq_one_iff g).mpr
        ((preserves_normal N phi phiN hphi g).mp
          ((QuotientGroup.eq_one_iff (phi g)).mp he)))
    obtain ⟨z,_hz,hz⟩ := (Nat.card_eq_two_iff' (1 : H ⧸ N)).mp hindex
    exact (hz (q (phi g)) hp).trans (hz (q g) hg).symm

include hindex hphi in
/-- The SAME actual parent yields the needed nontrivial field-invariant sign. -/
theorem original_parent_twist
    (theta : OrdinaryIrreducibleCharacter N)
    (chi : OrdinaryIrreducibleCharacter H)
    (hrestrict : ∀ n : N, chi.character (n : H)=theta.character n)
    (hinv : ∀ n : N, theta.character (phiN n)=theta.character n)
    (hnotfixed : ¬ ∀ g : H, chi.character (phi g)=chi.character g) :
    ∃ lambda : H →* ℂˣ,
      lambda≠1 ∧
      (∀ n : N, lambda (n : H)=1) ∧
      (∀ g : H, lambda g ^ 2=1) ∧
      (∀ g : H, lambda (phi g)=lambda g) ∧
      (∀ g : H, chi.character (phi g)=(lambda g : ℂ)*chi.character g) ∧
      (∀ g : H, chi.character g=(lambda g : ℂ)*chi.character (phi g)) := by
  let X : CharacterExtensions N (Irr.ofOrdinary theta) :=
    ⟨Irr.ofOrdinary chi,hrestrict⟩
  let Y : CharacterExtensions N (Irr.ofOrdinary theta) :=
    ⟨Irr.ofOrdinary (chi.pullbackOfEquiv phi),fun n => by
      change chi.character (phi (n : H))=theta.character n
      rw [hphi,hrestrict,hinv]⟩
  let ell := CharacterExtensions.difference N (Irr.ofOrdinary theta) Y X
  let lambda := ell.comp (QuotientGroup.mk' N)
  have hforward (g : H) :
      chi.character (phi g)=(lambda g : ℂ)*chi.character g := by
    have hh := congrArg (fun Z : CharacterExtensions N (Irr.ofOrdinary theta) => Z g)
      (CharacterExtensions.difference_smul N (Irr.ofOrdinary theta) Y X)
    rw [CharacterExtensions.smul_apply] at hh
    exact hh.symm
  have hsquare (g : H) : lambda g ^ 2=1 := by
    change ell (QuotientGroup.mk' N g)^2=1
    rw [←map_pow]
    have hg : (QuotientGroup.mk' N g)^2=1 := by
      simpa only [hindex] using (pow_card_eq_one' (x := QuotientGroup.mk' N g))
    rw [hg,map_one]
  refine ⟨lambda,?_,?_,hsquare,?_,hforward,?_⟩
  · intro he
    apply hnotfixed
    intro g
    simpa only [he,MonoidHom.one_apply,Units.val_one,one_mul] using hforward g
  · intro n
    change ell (QuotientGroup.mk' N (n : H))=1
    have hn : QuotientGroup.mk' N (n : H)=1 :=
      (QuotientGroup.eq_one_iff (n : H)).mpr n.property
    rw [hn,map_one]
  · intro g
    change ell (QuotientGroup.mk' N (phi g))=ell (QuotientGroup.mk' N g)
    rw [quotient_fixed N hindex phi phiN hphi]
  · intro g
    rw [hforward,←mul_assoc,←pow_two]
    have hh := congrArg (fun z : ℂˣ => (z : ℂ)) (hsquare g)
    have hs : (lambda g : ℂ)^2=1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using hh
    rw [hs,one_mul]

set_option pp.maxSteps 20000 in
#check original_parent_twist
end Feit.E7OrderSixParentTwistR49
