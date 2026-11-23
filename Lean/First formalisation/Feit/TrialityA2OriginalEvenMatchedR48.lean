import Feit.TrialityA2EvenSourceR48
import Feit.TrialityA2TwistedPrimaryR48
import Feit.TrialityFiniteLeviOriginalLocalR48
import Feit.TrialityOriginalJoinedMatchedR48

/-! Original T4 even-f all-three matched conclusion. The exact ordinary
source derives chi rational, theta=eta0*rho over Q(zeta3), and invariance.
The same T2 compact-support source constructs the complementary pair; the
actual split primary lift constructs etaHat and the rational odd rho twist.
Both genuine primary preimages are joined before the final matched pair.
No extension, common return or matched conclusion is an input. Geometric
source applicability/full actor identification remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalEvenMatchedR48
open CharacterExtensions EvenDTrialityA2InvarianceR44
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 CoprimeMultiplicitySourceGeometryR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
  (hcover : N ⊔ H=⊤) (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H))
  (Em E3 : Subgroup (A ⧸ N))

include hcover in
theorem original_even_all_three_matched
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (D : TrialityA2EvenSourceR48.Source N H chi theta)
    (um : actualUpper N Em) (hum : (um : A)∈H)
    (m : ℕ) (hperiodm : um^m=1) (horderm : orderOf (preimageMap N Em um)=m)
    (hgenm : Subgroup.zpowers (preimageMap N Em um)=⊤)
    (Dm : ∀ l, TrialityFiniteLeviOriginalLocalR48.Source
      (N := N) (H := H) (E := Em) (u := um) (huH := hum)
      (k := k) (p := p) (chi := chi l) (theta := theta l))
    (u3 : actualUpper N E3) (hu3 : (u3 : A)∈H)
    (n3 : ℕ) (hperiod3 : u3^n3=1) (horder3 : orderOf (preimageMap N E3 u3)=n3)
    (hgen3 : Subgroup.zpowers (preimageMap N E3 u3)=⊤)
    (hEta : ∀ c t, D.eta (torusOriginal N H E3 (lowerAction N H E3 u3 hu3 c t))=
      D.eta (torusOriginal N H E3 t))
    (hodd : Odd (Nat.card E3)) (hcomp : Em.IsComplement' E3)
    (hproper : N ⊓ H<N) (hcentral : Subgroup.centralizer (N : Set A)=⊥) :
    ∀ l, ∃ P : CyclotomicMatchedPairData N H (chi l).realization (conjugationImage N),
      P.alpha=(theta l).realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field=cyclotomicField 3 := by
  intro l
  let DA := Dm l
  have hm := TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support
    N H Em hcover um hum m hperiodm horderm hgenm (chi l) (theta l) DA
  unfold TrialityFiniteLeviOriginalLocalR48.LocalConclusion at hm
  obtain ⟨Xm,Ym,hm⟩ := hm
  obtain ⟨Y3,hY3⟩ := TrialityA2TwistedPrimaryR48.original_twisted_primary_extension
    N H E3 hcover u3 hu3 n3 hperiod3 horder3 hgen3 D.eta hEta
    (D.rho l) (theta l) (D.theta_twist l) (D.rho_rational l)
    (fun h t => TrialityA2EvenSourceR48.Source.rho_invariant N H chi theta D h l t)
    (TrialityA2EvenSourceR48.Source.eta_values N H chi theta D l) hodd (DA.brauer _)
  let A3 := quotientPreimage N E3
  let N3 := N.subgroupOf A3
  let hle := le_quotientPreimage N E3
  let chi3 := normalCharacter N (chi l) A3 hle
  let e := preimageQuotientEquiv N E3
  letI : IsCyclic (A3 ⧸ N3) := e.isCyclic.mpr inferInstance
  have hodd3 : Odd (Nat.card (A3 ⧸ N3)) := by
    rw [Nat.card_congr e.toEquiv]
    exact hodd
  have hfield3 : chi3.field=⊥ :=
    (normalCharacter_field N (chi l) A3 hle).trans (TrialityA2EvenSourceR48.Source.upper_rational N H chi theta D l)
  have hinv3 (a : A3) (n : N3) : chi3 (conjugationAction N3 a n)=chi3 n := by
    rw [normalCharacter_apply,normalCharacter_apply]
    exact TrialityA2EvenSourceR48.Source.upper_invariant N H chi theta D (a : A) l (Subgroup.subgroupOfEquivOfLe hle n)
  have hreal3 (n : N3) : star (chi3 n)=chi3 n := by
    have hn : chi3 n∈(⊥ : IntermediateField ℚ ℂ) := hfield3 ▸ mem_characterField chi3 n
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hn
    rw [← hr]
    simp
  obtain ⟨X3,_,hX3,_⟩ := unique_real_extension N3 chi3 hodd3 (DA.brauer A3) hinv3 hreal3
  have hXfield : X3.val.field=⊥ := hX3.trans hfield3
  have h3 : CyclicJoining.LocalCommonReturn N (N.subgroupOf H) (chi l) (theta l)
      (commonQuotientEquiv N H hcover) E3 X3 Y3 := by
    intro tau hfix
    refine ⟨1,?_,?_⟩
    · intro a
      have hf : X3.val.field≤(theta l).field := by rw [hXfield]; exact bot_le
      have hv := (X3.val.fixes_field_iff_fixes_closureValue tau).mp
        (fun z hz => hfix z (hf hz)) a
      rw [hv,Irr.closureValue_coe]
      simp only [MonoidHom.one_apply,Units.val_one,one_mul]
    · intro h
      have hv := (Y3.val.fixes_field_iff_fixes_closureValue tau).mp
        (fun z hz => hfix z (hY3 hz)) h
      rw [hv,Irr.closureValue_coe]
      simp only [MonoidHom.one_apply,Units.val_one,one_mul]
  have hf : (chi l).field≤(theta l).field := by
    rw [TrialityA2EvenSourceR48.Source.upper_rational N H chi theta D l]
    exact bot_le
  obtain ⟨X,Y,_,_,_,_,hr⟩ := CyclicJoining.cyclic_joining
    N H hcover (chi l) (theta l) (DA.brauer A) (DA.brauer H)
    (fun a n => TrialityA2EvenSourceR48.Source.upper_invariant N H chi theta D a l n)
    (fun h t => TrialityA2EvenSourceR48.Source.lower_invariant N H chi theta D h l t)
    hf Em E3 hcomp Xm X3 Ym Y3 hm h3
  obtain ⟨P,hP,hPfield,_,_⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    N H hcover hproper hcentral (chi l) (theta l) X Y (DA.brauer A) (DA.brauer H) hr
  exact ⟨P,hP,hPfield.trans (TrialityA2EvenSourceR48.Source.lower_third_field N H chi theta D l)⟩

#check original_even_all_three_matched
end Feit.TrialityA2OriginalEvenMatchedR48
