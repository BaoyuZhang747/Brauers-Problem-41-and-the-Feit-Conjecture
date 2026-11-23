import Feit.CyclicLeviCharacterLineR28
import Feit.CyclicLiftLeviProjectionR25
import Feit.CuspidalSignedVirtualBridgeR29

/-! The toral branch uses the prescribed root itself as the value of a line
on the original cyclic quotient. The positive coefficient ratio and its
all-element character response are derived before any local application. -/
noncomputable section
namespace Feit.CyclicLeviToralSameRootR29
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CuspidalSignedVirtualBridgeR29 (complexLine)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)

local notation "HL" => carrier phi L 1
local notation "NL" => Subgroup.subgroupOf (lower phi L) (carrier phi L 1)

set_option Elab.async false

include hL in
/-- One extension, with the SAME root as generator value, precedes every
coefficient automorphism and quotient line with positive ratio `tau(t)/t`.
The premise `htheta` is the literal toral `lambda=1` dictionary. -/
theorem exists_extension (f : ℕ) (horder : orderOf phi = f)
    (t : cyclotomicClosureˣ) (ht : (t : cyclotomicClosure) ^ f = 1) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∀ (theta : Irr NL), (∀ n : NL, theta n = 1) →
    ∀ hHL : BrauerRealisationInput HL,
    ∃ X : CharacterExtensions NL theta,
      X.val (generator phi L 1) = ((t : cyclotomicClosure) : ℂ) ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (ell : HL ⧸ NL →* cyclotomicClosureˣ),
        (ell (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) =
          tau (t : cyclotomicClosure) / (t : cyclotomicClosure) →
        Irr.galoisConjugate hHL tau X.val =
          X.val.twist ((complexLine ell).comp (QuotientGroup.mk' NL)) := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  intro theta htheta hHL
  let g : HL ⧸ NL := QuotientGroup.mk' NL (generator phi L 1)
  have hg : ∀ x : HL ⧸ NL, x ∈ Subgroup.zpowers g := by
    intro x
    rw [show Subgroup.zpowers g = ⊤ from
      CyclicLiftLeviProjectionR25.quotient_generator phi L hL]
    exact Subgroup.mem_top x
  have hgorder : orderOf g = f :=
    CyclicLiftQuotientR14.generator_order phi L 1 hL (Subgroup.one_mem _)
      f horder (map_one phi) (by simpa only [one_pow] using L.one_mem)
  have htunit : t ^ f = 1 := Units.ext ht
  have hdiv : orderOf t ∣ orderOf g := by
    rw [hgorder]
    exact orderOf_dvd_of_pow_eq_one htunit
  let a : HL ⧸ NL →* cyclotomicClosureˣ :=
    monoidHomOfForallMemZpowers hg hdiv
  have ha : a g = t := monoidHomOfForallMemZpowers_apply_gen hg hdiv
  let line : HL →* ℂˣ := (complexLine a).comp (QuotientGroup.mk' NL)
  let chi : Irr HL := Irr.ofOrdinary
    (OrdinaryIrreducibleCharacter.ofLinearCharacter line)
  have hval (x : HL) : chi x =
      ((a (QuotientGroup.mk' NL x) : cyclotomicClosure) : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character line x
  let X : CharacterExtensions NL theta := ⟨chi, fun n => by
    rw [hval]
    have hn : QuotientGroup.mk' NL (n : HL) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr n.property
    rw [hn, map_one]
    exact (htheta n).symm⟩
  refine ⟨X, ?_, ?_⟩
  · change chi (generator phi L 1) = _
    rw [hval]
    change ((a g : cyclotomicClosure) : ℂ) = _
    rw [ha]
  · intro tau ell hell
    have hline : (Units.map tau.toMonoidHom).comp a = ell * a := by
      apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
      apply Units.ext
      change tau (a g : cyclotomicClosure) =
        (ell g : cyclotomicClosure) * (a g : cyclotomicClosure)
      rw [ha, hell]
      exact (div_mul_cancel₀ _ t.ne_zero).symm
    have hclosure (x : HL) : chi.closureValue x =
        (a (QuotientGroup.mk' NL x) : cyclotomicClosure) := by
      apply Subtype.ext
      exact (Irr.closureValue_coe chi x).trans (hval x)
    apply Irr.ext
    intro x
    rw [Irr.galoisConjugate_apply, Irr.twist_apply]
    change (tau (chi.closureValue x) : ℂ) =
      ((ell (QuotientGroup.mk' NL x) : cyclotomicClosure) : ℂ) * chi x
    rw [hclosure, hval]
    have hv := congrArg (fun u : cyclotomicClosureˣ => (u : cyclotomicClosure))
      (DFunLike.congr_fun hline (QuotientGroup.mk' NL x))
    change tau (a (QuotientGroup.mk' NL x) : cyclotomicClosure) =
      (ell (QuotientGroup.mk' NL x) : cyclotomicClosure) *
        (a (QuotientGroup.mk' NL x) : cyclotomicClosure) at hv
    simpa only [IntermediateField.coe_mul] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) hv

#check exists_extension

end Feit.CyclicLeviToralSameRootR29
