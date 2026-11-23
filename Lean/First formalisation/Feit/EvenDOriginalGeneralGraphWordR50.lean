import Feit.EvenDOriginalRootWordR50

/-! Original split Case1 with an arbitrary finite graph group, including
the Sym3 graph action in D4. Trivial intersection with the entire graph
factor makes the field projection injective. Reuse the retained canonical
cyclic-subgroup generator; no graph-group classification is needed. The
chosen graph component has r-th power one, so the SAME algebraic graph/
field word has r-th power the original Frobenius. This extends the older
C2-only interface without claiming a triality action on an orthogonal
natural module. Actual group/point/outer dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGeneralGraphWordR50
open CyclicSubgroupCanonicalGeneratorR6

theorem original_graph_field_generator
    {Gamma C : Type} [Group Gamma] [Finite Gamma]
    [CommGroup C] [Finite C] [IsCyclic C]
    (field : C) (hfield : orderOf field=Nat.card C)
    (E : Subgroup (Gamma × C))
    (hgraph : ∀ g : Gamma, (g,1)∈E → g=1) :
    ∃ (g : Gamma) (k r : ℕ), 0<k ∧ 0<r ∧ k*r=Nat.card C ∧
      E=Subgroup.zpowers (g,field^k) ∧ orderOf (g,field^k)=r ∧ g^r=1 := by
  let q : E →* C := (MonoidHom.snd Gamma C).comp E.subtype
  have hinj : Function.Injective q := by
    apply q.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro u hu
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    have hs : u.val.2=1 := hu
    have hp : (u.val.1,1)∈E := by simpa only [←hs] using u.property
    exact Prod.ext (hgraph u.val.1 hp) hs
  have hc : Nat.card q.range=Nat.card E :=
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have hm := canonical_generator_mem C field hfield q.range
  have ho := canonical_generator_order C field hfield q.range
  rw [hc] at hm ho
  obtain ⟨u,hu⟩ := hm
  have hou : orderOf u.val=Nat.card E := by
    calc
      orderOf u.val = orderOf u := orderOf_injective E.subtype Subtype.coe_injective u
      _ = orderOf (q u) := (orderOf_injective q hinj u).symm
      _ = Nat.card E := by rw [hu,ho]
  have hgen : E=Subgroup.zpowers u.val := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.property)
    rw [Nat.card_zpowers,hou]
  have heq : u.val=(u.val.1,field^(Nat.card C/Nat.card E)) := Prod.ext rfl hu
  have hdiv : Nat.card E ∣ Nat.card C := Subgroup.card_dvd_of_injective q hinj
  refine ⟨u.val.1,Nat.card C/Nat.card E,Nat.card E,
    Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdiv) Nat.card_pos,
    Nat.card_pos,Nat.div_mul_cancel hdiv,?_,?_,?_⟩
  · exact hgen.trans (congrArg Subgroup.zpowers heq)
  · exact (congrArg orderOf heq).symm.trans hou
  · have hp : u.val^(Nat.card E)=1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := u))
    exact congrArg Prod.fst hp

private theorem point_power
    {S G : Type} [Group S] [Group G] (e : S →* G)
    (a : MulAut S) (b : MulAut G) (h : ∀ s, e (a s)=b (e s))
    (n : ℕ) (s : S) : e ((a^n) s)=(b^n) (e s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ',MulAut.mul_apply]
    rw [h,ih]

/-- SAME original generator and algebraic root, with no C2 restriction. -/
theorem original_general_graph_root_word
    {Gamma C S G : Type} [Group Gamma] [Finite Gamma]
    [CommGroup C] [Finite C] [IsCyclic C] [Group S] [Group G]
    (field : C) (hfield : orderOf field=Nat.card C)
    (E : Subgroup (Gamma × C))
    (hgraph : ∀ g : Gamma, (g,1)∈E → g=1)
    (rho : Gamma × C →* MulAut S) (hrho : Function.Injective rho)
    (houter : ∀ w, rho w∈(MulAut.conj : S →* MulAut S).range → w=1)
    (e : S →* G) (graph : Gamma →* MulAut G) (Fp : MulAut G)
    (hcomm : ∀ g, Commute (graph g) Fp)
    (hgraphPoint : ∀ g s, e (rho (g,1) s)=graph g (e s))
    (hfieldPoint : ∀ s, e (rho (1,field) s)=Fp (e s)) :
    ∃ (g : Gamma) (k r : ℕ), 0<k ∧ 0<r ∧ k*r=Nat.card C ∧
      E.map rho=Subgroup.zpowers (rho (g,field^k)) ∧
      orderOf (rho (g,field^k))=r ∧
      (graph g*Fp^k)^r=Fp^(Nat.card C) ∧
      (∀ s, e (rho (g,field^k) s)=(graph g*Fp^k) (e s)) ∧
      ∀ z : Subgroup.zpowers (rho (g,field^k)),
        z.val∈(MulAut.conj : S →* MulAut S).range → z=1 := by
  obtain ⟨g,k,r,hk,hr,hkr,hE,ho,hg⟩ :=
    original_graph_field_generator field hfield E hgraph
  have himage : E.map rho=Subgroup.zpowers (rho (g,field^k)) := by
    rw [hE,MonoidHom.map_zpowers]
  refine ⟨g,k,r,hk,hr,hkr,himage,?_,?_,?_,?_⟩
  · rw [orderOf_injective rho hrho,ho]
  · rw [((hcomm g).pow_right k).mul_pow,←map_pow,hg,map_one,one_mul,
      ←pow_mul,hkr]
  · intro s
    have hw : (g,field^k)=(g,1)*(1,field)^k := by simp
    rw [hw,map_mul,map_pow,MulAut.mul_apply,hgraphPoint,
      point_power e _ Fp hfieldPoint]
    rfl
  · intro z hz
    have hm : z.val∈E.map rho := by rw [himage]; exact z.property
    obtain ⟨w,hw,heq⟩ := hm
    have hwone := houter w (by rw [heq]; exact hz)
    apply Subtype.ext
    change z.val=1
    rw [←heq,hwone,map_one]

set_option pp.maxSteps 20000 in
#check original_graph_field_generator
set_option pp.maxSteps 20000 in
#check original_general_graph_root_word
end Feit.EvenDOriginalGeneralGraphWordR50
