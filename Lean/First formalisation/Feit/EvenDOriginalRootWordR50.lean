import Feit.NoPureGraphWordRealizationR6
import Feit.EvenDOriginalSeriesRootR49

/-! Original split/twisted even-D root words. The retained finite word
calculation chooses the generator. The actual original point inclusion and
the same graph/positive-field squares transport that word to the algebraic
point group, where its required power is derived. No Type-A matrix model,
selected root, root power, cyclic generator or outer-faithfulness outcome is
assumed. The natural graph/field action and its injection modulo inner
automorphisms remain the precise original structural dictionary. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalRootWordR50

private theorem power_square
    {S G : Type*} [Group S] [Group G] (e : S →* G)
    (a : MulAut S) (b : MulAut G) (h : ∀ s, e (a s)=b (e s))
    (n : ℕ) (s : S) : e ((a^n) s)=(b^n) (e s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ',MulAut.mul_apply]
    rw [h,ih]

private theorem outer_of_image
    {W S : Type*} [Group W] [Group S]
    (rho : W →* MulAut S) (E : Subgroup W) (phi : MulAut S)
    (himage : E.map rho=Subgroup.zpowers phi)
    (houter : ∀ w : W, rho w∈(MulAut.conj : S →* MulAut S).range → w=1) :
    ∀ z : Subgroup.zpowers phi,
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1 := by
  intro z hz
  have hzimage : z.val∈E.map rho := by rw [himage]; exact z.property
  obtain ⟨w,hw,heq⟩ := hzimage
  have hwone : w=1 := houter w (by rw [heq]; exact hz)
  apply Subtype.ext
  change z.val=1
  rw [←heq,hwone,map_one]

/-- The SAME original split root and its finite generator. Pure-graph
exclusion supplies the even graph exponent in the r-th power. -/
theorem original_split_root_word
    {S G : Type} [Group S] [Group G]
    (f : ℕ) (hf : 0<f)
    (E : Subgroup (LinearGraphFieldWordsR6.Outer f))
    (hno : LinearGraphFieldWordsR6.graph f∉E)
    (rho : LinearGraphFieldWordsR6.Outer f →* MulAut S)
    (hrho : Function.Injective rho)
    (houter : ∀ w, rho w∈(MulAut.conj : S →* MulAut S).range → w=1)
    (e : S →* G) (gamma Fp : MulAut G)
    (hgamma : gamma^2=1) (hcomm : Commute gamma Fp)
    (hgraph : ∀ s, e (rho (LinearGraphFieldWordsR6.graph f) s)=gamma (e s))
    (hfield : ∀ s, e (rho (LinearGraphFieldWordsR6.field f) s)=Fp (e s)) :
    ∃ d k r : ℕ, d≤1 ∧ 0<k ∧ 0<r ∧ k*r=f ∧
      E.map rho=Subgroup.zpowers (rho (LinearGraphFieldWordsR6.word f d k)) ∧
      orderOf (rho (LinearGraphFieldWordsR6.word f d k))=r ∧
      (gamma^d*Fp^k)^r=Fp^f ∧
      (∀ s, e (rho (LinearGraphFieldWordsR6.word f d k) s)=
        (gamma^d*Fp^k) (e s)) ∧
      ∀ z : Subgroup.zpowers (rho (LinearGraphFieldWordsR6.word f d k)),
        z.val∈(MulAut.conj : S →* MulAut S).range → z=1 := by
  obtain ⟨d,k,r,hd,hk,hr,_,_,hkr,hE,ho,he,_⟩ :=
    NoPureGraphWordRealizationR6.linear_generator f hf E hno
  have himage : E.map rho=Subgroup.zpowers (rho (LinearGraphFieldWordsR6.word f d k)) := by
    rw [hE,MonoidHom.map_zpowers]
  refine ⟨d,k,r,hd,hk,hr,hkr,himage,?_,?_,?_,?_⟩
  · rw [orderOf_injective rho hrho,ho]
  · exact NoPureGraphWordRealizationR6.linear_iteration gamma Fp hgamma hcomm d k r f he hkr
  · intro s
    simp only [LinearGraphFieldWordsR6.word,map_mul,map_pow,MulAut.mul_apply]
    rw [power_square e _ gamma hgraph d,power_square e _ Fp hfield k]
  · exact outer_of_image rho E _ himage houter

/-- The SAME original twisted root. Odd order and the actual graph/field
word are supplied by the retained C_(2f) subgroup calculation. -/
theorem original_twisted_root_word
    {S G : Type} [Group S] [Group G]
    (f : ℕ) (hf : 0<f)
    (E : Subgroup (UnitaryNoGraphOrderR6.Outer f))
    (hno : UnitaryNoGraphOrderR6.graph f∉E)
    (rho : UnitaryNoGraphOrderR6.Outer f →* MulAut S)
    (hrho : Function.Injective rho)
    (houter : ∀ w, rho w∈(MulAut.conj : S →* MulAut S).range → w=1)
    (e : S →* G) (gamma Fp : MulAut G)
    (hgamma : gamma^2=1) (hcomm : Commute gamma Fp)
    (hgraph : ∀ s, e (rho (UnitaryNoGraphOrderR6.graph f) s)=gamma (e s))
    (hfield : ∀ s, e (rho (UnitaryNoGraphOrderR6.field f) s)=Fp (e s)) :
    ∃ k r : ℕ, 0<k ∧ 0<r ∧ Odd r ∧ k*r=f ∧
      E.map rho=Subgroup.zpowers
        (rho (UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^k)) ∧
      orderOf (rho (UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^k))=r ∧
      (gamma*Fp^k)^r=gamma*Fp^f ∧
      (∀ s, e (rho (UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^k) s)=
        (gamma*Fp^k) (e s)) ∧
      ∀ z : Subgroup.zpowers
        (rho (UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^k)),
        z.val∈(MulAut.conj : S →* MulAut S).range → z=1 := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  obtain ⟨hk,_,hkr,_,_⟩ := UnitaryNoGraphOrderR6.step_relations f hf E hno
  have hr := UnitaryNoGraphOrderR6.subgroup_card_odd f hf E hno
  have hE := UnitaryNoGraphGeneratorR6.graph_field_generates f hf E hno
  have ho := (UnitaryNoGraphGeneratorR6.generator_mem_order f hf E hno).2
  rw [←UnitaryNoGraphGeneratorR6.graph_field_restriction f hf E hno] at ho
  have himage : E.map rho=Subgroup.zpowers
      (rho (UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^(f/Nat.card E))) := by
    calc
      E.map rho = (Subgroup.zpowers
        (UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^(f/Nat.card E))).map rho :=
          congrArg (fun H : Subgroup (UnitaryNoGraphOrderR6.Outer f) => H.map rho) hE
      _ = _ := by rw [MonoidHom.map_zpowers]
  refine ⟨f/Nat.card E,Nat.card E,hk,Nat.card_pos,hr,hkr,himage,?_,?_,?_,?_⟩
  · rw [orderOf_injective rho hrho,ho]
  · exact NoPureGraphWordRealizationR6.unitary_iteration gamma Fp hgamma hcomm _ _ f hr hkr
  · intro s
    simp only [map_mul,map_pow,MulAut.mul_apply]
    rw [hgraph,power_square e _ Fp hfield]
  · exact outer_of_image rho E _ himage houter

set_option pp.maxSteps 20000 in
#check original_split_root_word
set_option pp.maxSteps 20000 in
#check original_twisted_root_word
end Feit.EvenDOriginalRootWordR50
