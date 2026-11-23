import Feit.TrialityOriginalJoinedMatchedR48
import Feit.EvenDTrialityA2FieldsR44
import Feit.OddDualityTheorem

/-! Triality T4 with odd f: the actual three-label series and its distinct
scaled degrees give rationality and full actor invariance internally. The
retained odd-duality theorem constructs the rational extension, paired with
the literal trivial character of the actual outer complement. No rational
character, extension, common-return or matched outcome is a source premise.
The original series/outer geometry remains a precise cited application. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalOddMatchedR48
open CharacterExtensions EvenDTrialityA2InvarianceR44
open CoprimeMultiplicitySourceGeometryR2

/-- All original A2 labels in the odd-f branch have the required pair with
literal trivial lower character, on the actual full original ambient. -/
theorem original_odd_all_three_matched
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H=⊤) (hintersection : N ⊓ H=⊥) (hN : N≠⊥)
    (hcentral : Subgroup.centralizer (N : Set A)=⊥)
    (f : ℕ) (hf : Odd f) (hcard : Nat.card (A ⧸ N)=3*f)
    (q delta : ℤ) (hq : 2≤q) (hdelta : delta=1 ∨ delta= -1)
    (chi : Label → Irr N) (scale : ℚ) (hscale : scale≠0)
    (hdegree : ∀ l, ((chi l).degree : ℚ)=scale*(degree q delta l : ℚ))
    (hBN : BrauerRealisationInput N)
    (hseriesGalois : ∀ tau l, Irr.galoisConjugate hBN tau (chi l)∈Set.range chi)
    (hseriesActor : ∀ a l, Irr.domainConjugate (conjugationAction N a) (chi l)∈Set.range chi)
    (hBA : BrauerRealisationInput A) (hBH : BrauerRealisationInput H) :
    ∀ l, ∃ P : CyclotomicMatchedPairData N H (chi l).realization (conjugationImage N),
      P.alpha=(EvenDTrialityA2FieldsR44.line (1 : N.subgroupOf H →* ℂˣ)).realization.pullbackOfEquiv
        (intersectionEquiv N H).symm ∧ P.alpha.field=⊥ := by
  have hodd : Odd (Nat.card (A ⧸ N)) := by
    rw [hcard]
    exact (by decide : Odd 3).mul hf
  have hproper : N ⊓ H<N := by
    rw [hintersection]
    exact bot_lt_iff_ne_bot.mpr hN
  let theta := EvenDTrialityA2FieldsR44.line (1 : N.subgroupOf H →* ℂˣ)
  have ht : theta.field=⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro t
    simp only [theta,EvenDTrialityA2FieldsR44.line_apply,MonoidHom.one_apply,Units.val_one]
    exact one_mem _
  let Yirr := EvenDTrialityA2FieldsR44.line (1 : H →* ℂˣ)
  have hYfield : Yirr.field=⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro h
    simp only [Yirr,EvenDTrialityA2FieldsR44.line_apply,MonoidHom.one_apply,Units.val_one]
    exact one_mem _
  let Y : CharacterExtensions (N.subgroupOf H) theta := ⟨Yirr,by
    intro t
    simp only [Yirr,theta,EvenDTrialityA2FieldsR44.line_apply,MonoidHom.one_apply]⟩
  intro l
  have hfield := EvenDTrialityA2FieldsR44.upper_field_eq_bot q delta hq hdelta
    chi scale hscale hdegree hBN hseriesGalois l
  have hinv (a : A) (n : N) : chi l (conjugationAction N a n)=chi l n :=
    full_actor_invariant q delta hq hdelta chi scale hscale hdegree
      (conjugationAction N) hseriesActor a l n
  have hreal (n : N) : star (chi l n)=chi l n := by
    have hn : chi l n∈(⊥ : IntermediateField ℚ ℂ) := hfield ▸ mem_characterField (chi l) n
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hn
    rw [← hr]
    simp
  obtain ⟨X,_,hX,_⟩ := unique_real_extension N (chi l) hodd hBA hinv hreal
  have hXfield : X.val.field=⊥ := hX.trans hfield
  have hreturn : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure theta.field tau → ∃ line : A ⧸ N →* ℂˣ,
        (∀ a : A, (tau (X.val.closureValue a) : ℂ)=
          (line (QuotientGroup.mk' N a) : ℂ)*X a) ∧
        (∀ h : H, (tau (Y.val.closureValue h) : ℂ)=
          (line (QuotientGroup.mk' N (h : A)) : ℂ)*Y h) := by
    intro tau hfix
    refine ⟨1,?_,?_⟩
    · intro a
      have hf : X.val.field≤theta.field := by rw [hXfield,ht]
      have hv := (X.val.fixes_field_iff_fixes_closureValue tau).mp
        (fun z hz => hfix z (hf hz)) a
      rw [hv,Irr.closureValue_coe]
      simp only [MonoidHom.one_apply,Units.val_one,one_mul]
    · intro h
      have hf : Y.val.field≤theta.field := by change Yirr.field≤theta.field; rw [hYfield,ht]
      have hv := (Y.val.fixes_field_iff_fixes_closureValue tau).mp
        (fun z hz => hfix z (hf hz)) h
      rw [hv,Irr.closureValue_coe]
      simp only [MonoidHom.one_apply,Units.val_one,one_mul]
  obtain ⟨P,hP,hPfield,_,_⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    N H hcover hproper hcentral (chi l) theta X Y hBA hBH hreturn
  exact ⟨P,hP,hPfield.trans ht⟩

#check original_odd_all_three_matched
end Feit.TrialityA2OriginalOddMatchedR48
