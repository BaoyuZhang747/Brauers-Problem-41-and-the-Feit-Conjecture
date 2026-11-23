import Feit.TrialityPrimaryFiniteLeviLocalR48
import Feit.PrimeFreeMultiplicity

/-! Original T3 stable-radical selection on the SAME primary lower preimage.
Original Levi elements lie in each parabolic and act by inner conjugation;
this derives their trivial action. The resulting actual quotient is the
original E3, so the existing p-group fixed-point theorem applies to the
32^f or2^f parabolic count. Radical covariance then supplies the same stable
radical. The rotated geometric model and exact chamber-count application
remain explicit; no root/parabolic classification or even-D substitution. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalPrimaryRadicalR50
open CharacterExtensions TrialityCoprimeOriginalComplementR45

variable {A : Type} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] (E3 : Subgroup (A ⧸ N))
    (hcover : N ⊔ H=⊤)

include hcover in
theorem original_stable_parabolic
    (a f : ℕ) (hcard : Nat.card E3=3^a)
    {P : Type} [Finite P] [MulAction (actualLower N H E3) P]
    (hcount : Nat.card P=32^f ∨ Nat.card P=2^f)
    {G : Type*} [Group G]
    (parabolic : P → Subgroup G) (hfaithful : Function.Injective parabolic)
    (iota : (actualNormal N E3).subgroupOf (actualLower N H E3) →* G)
    (hcontains : ∀ (x : P) l, iota l∈parabolic x)
    (hinner : ∀ (l : (actualNormal N E3).subgroupOf (actualLower N H E3)) (x : P),
      parabolic ((l : actualLower N H E3) • x)=
        (parabolic x).map (MulAut.conj (iota l)).toMonoidHom) :
    ∃ x : P, ∀ u : actualLower N H E3, u • x=x := by
  classical
  let U := actualLower N H E3
  let L : Subgroup U := (actualNormal N E3).subgroupOf (actualLower N H E3)
  have htrivial : ∀ (l : L) (x : P), (l : U) • x=x := by
    intro l x
    apply hfaithful
    rw [hinner]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((parabolic x).le_normalizer (hcontains x l))
  let action : U →* Equiv.Perm P := MulAction.toPermHom U P
  have hkernel : L≤action.ker := by
    intro l hl
    change action l=1
    apply Equiv.ext
    intro x
    exact htrivial ⟨l,hl⟩ x
  let quotientAction : U ⧸ L →* Equiv.Perm P := QuotientGroup.lift L action hkernel
  letI : MulAction (U ⧸ L) P := MulAction.compHom P quotientAction
  have hquotient : Nat.card (U ⧸ L)=3^a := by
    let e := (commonQuotientEquiv (actualNormal N E3) (actualLower N H E3)
      (TrialityPrimaryFiniteLeviLocalR48.primary_cover N H E3 hcover)).trans
        (preimageQuotientEquiv N E3)
    exact (Nat.card_congr e.toEquiv).trans hcard
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : IsPGroup 3 (U ⧸ L) := IsPGroup.of_card hquotient
  have hnot : ¬3 ∣ Nat.card P := by
    intro hd
    rcases hcount with hc | hc
    · rw [hc] at hd
      have hb : 3 ∣ 32 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
      norm_num at hb
    · rw [hc] at hd
      have hb : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
      norm_num at hb
  obtain ⟨x,hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card P hnot
  refine ⟨x,?_⟩
  intro u
  exact hx (QuotientGroup.mk' L u)

include hcover in
theorem original_stable_radical
    (a f : ℕ) (hcard : Nat.card E3=3^a)
    {P : Type} [Finite P] [MulAction (actualLower N H E3) P]
    (hcount : Nat.card P=32^f ∨ Nat.card P=2^f)
    {G : Type*} [Group G]
    (parabolic : P → Subgroup G) (hfaithful : Function.Injective parabolic)
    (iota : (actualNormal N E3).subgroupOf (actualLower N H E3) →* G)
    (hcontains : ∀ (x : P) l, iota l∈parabolic x)
    (hinner : ∀ (l : (actualNormal N E3).subgroupOf (actualLower N H E3)) (x : P),
      parabolic ((l : actualLower N H E3) • x)=
        (parabolic x).map (MulAut.conj (iota l)).toMonoidHom)
    {R : Type*} [MulAction (actualLower N H E3) R]
    (radical : P → R) (hradical : ∀ (u : actualLower N H E3) (x : P), radical (u • x)=u • radical x) :
    ∃ x : P, (∀ u : actualLower N H E3, u • x=x) ∧
      ∀ u : actualLower N H E3, u • radical x=radical x := by
  obtain ⟨x,hx⟩ := original_stable_parabolic N H E3 hcover a f hcard hcount
    parabolic hfaithful iota hcontains hinner
  refine ⟨x,hx,?_⟩
  intro u
  rw [← hradical,hx]

#check original_stable_parabolic
#check original_stable_radical
end Feit.TrialityOriginalPrimaryRadicalR50
