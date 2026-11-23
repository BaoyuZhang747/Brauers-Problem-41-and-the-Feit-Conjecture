import Feit.EvenDOriginalCharacterPairLiftR50

/-! Restrict the SAME full rational normalizer quotient used to select the
original pair lift. Its inner-pair kernel and dual transport are derived,
then the retained D3 theorem gives the exact rational Levi. The normalized
inner dual representative, quotient kernels/surjectivity and ordinary
series partition are precise original inputs; no inner-normalizer result
is assumed. Rational normalization and inverse anti-isomorphism conventions
are those of the retained source attachment, not arbitrary dual choices. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalSameQuotientInnerR50
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalInnerSeriesNormalizerR50

theorem original_same_quotient_inner
    {S X T D Q Qstar : Type} [Group S] [Group T] [Group D]
    [Group Q] [Group Qstar] [MulAction (MulAut S) X]
    (x : X) (M : Subgroup S)
    (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
    (Mstar : Subgroup T) (i : D →* T) (s : T)
    (hcentral : Mstar=Subgroup.centralizer ({s} : Set T))
    (E : T → Set (Irr M))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : S)∈MulAction.stabilizer (MulAut S) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : S),hLeviInner m⟩=MulAut.conj m)
    (dualAction : MulAction.stabilizer (MulAut S) x → MulAut T)
    (hcovariance : ∀ a t chi, chi∈E t ↔
      Irr.automorphism (lower a) chi∈E (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t, E (z*t*z⁻¹)=E t)
    (q : primalNormalizer (S := S) x →* Q)
    (hqker : q.ker=M.comap (primalNormalizer (S := S) x).subtype)
    (qstar : ((Subgroup.normalizer (Mstar : Set T)).comap i) →* Qstar)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=Mstar.comap
      (i.comp ((Subgroup.normalizer (Mstar : Set T)).comap i).subtype))
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ n : primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (Mstar : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : Mstar, Fstar (l : T)=(l : T) ∧
        ∀ t∈Mstar, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hnonempty : ∃ chi, chi∈E s)
    (hpartition : ∀ d : ((Subgroup.normalizer (Mstar : Set T)).comap i),
      (∃ chi, chi∈E (i (d : D)*s*(i (d : D))⁻¹) ∧ chi∈E s) →
        ∃ l : Mstar.comap
          (i.comp ((Subgroup.normalizer (Mstar : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=
            i (l.val : D)*s*(i (l.val : D))⁻¹) :
    ∀ n : S, MulAut.conj n∈pairStabilizer x lower (E s) ↔ n∈M := by
  let DN := (Subgroup.normalizer (Mstar : Set T)).comap i
  let iN : DN →* T := i.comp DN.subtype
  let MN : Subgroup DN := Mstar.comap iN
  have hinc : innerPair x M lower (E s) ≤ primalNormalizer (S := S) x := by
    intro n hn
    exact ((mem_pair_iff x lower (E s) (MulAut.conj n)).mp hn).1
  let inc := Subgroup.inclusion hinc
  let qi := q.comp inc
  have hqi : qi.ker=M.comap (innerPair x M lower (E s)).subtype := by
    ext n
    change q (inc n)=1 ↔ (n : S)∈M
    change inc n∈q.ker ↔ (n : S)∈M
    rw [hqker]
    rfl
  have htransport (n : innerPair x M lower (E s)) :
      ∃ d : DN, duality (qi n)=qstar d ∧
        ∃ l : MN, iN d*s*(iN d)⁻¹=iN l.val*s*(iN l.val)⁻¹ := by
    obtain ⟨d,hd⟩ := hqstar (duality (qi n))
    obtain ⟨l,hlF,hl⟩ := hrepresentative (inc n) d hd.symm
    obtain ⟨hn,hstable⟩ :=
      (mem_pair_iff x lower (E s) (MulAut.conj (n : S))).mp n.property
    let a : MulAction.stabilizer (MulAut S) x := ⟨MulAut.conj (n : S),hn⟩
    have hsM : s∈Mstar := by
      rw [hcentral]
      exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have hformula : dualAction a s=(l : T)*(iN d*s*(iN d)⁻¹)*(l : T)⁻¹ := by
      calc
        _ = ((l : T)*iN d)*s*(((l : T)*iN d)⁻¹) := hl s hsM
        _ = _ := by group
    obtain ⟨chi,hchi⟩ := hnonempty
    have ht := (hcovariance a s chi).mp hchi
    rw [hformula,hrational (l : T) hlF] at ht
    have hs := (hstable chi).mp hchi
    exact ⟨d,hd.symm,hpartition d ⟨_,ht,hs⟩⟩
  apply original_inner_iff x M lower (E s) hLeviInner hLowerInner qi hqi
    iN MN s qstar hqstarKer duality.toMonoidHom duality.injective
  · rw [←hcentral]
  · exact htransport

set_option pp.maxSteps 20000 in
#check original_same_quotient_inner
end Feit.EvenDOriginalSameQuotientInnerR50
