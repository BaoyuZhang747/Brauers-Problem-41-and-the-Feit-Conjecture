import Feit.OrdinarySurjectiveInflationR6
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The nonsplit E8 census uses the canonical Jordan family. The first
lemma derives its conjugation square from the inverse-parameter square
and the SAME rational inverter. The two nonreal E6 labels and the three
rational A2 labels then give six nonreal characters, two cuspidal and four
noncuspidal. An independently constructed HC four-family exhausts the last
set by injectivity and cardinality; no equality of ambient Jordan maps is
used. The HC membership premise in the last lemma is an internal native
join, not a published raw source or the desired four-character outcome. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalCensusR51

def IsReal {G : Type} [Group G] (chi : Irr G) : Prop :=
  ∀ g, star (chi g) = chi g

section Inverter
variable {G I T A : Type} [Group G]
  (J : T → I × Fin 3 → Irr G) (move : A → T → T)
  (act : A → I × Fin 3 → I × Fin 3) (conjLabel : I → I)
  (s sInv : T) (a : A)
  (hSV : ∀ i j g, star (J s (i,j) g) = J sInv (conjLabel i,j) g)
  (horbit : ∀ t l, J (move a t) (act a l) = J t l)
  (hinverts : sInv = move a s) (hlabels : ∀ l, act a l = l)

include hSV horbit hinverts hlabels in
theorem original_canonical_conjugation (i : I) (j : Fin 3) (g : G) :
    star (J s (i,j) g) = J s (conjLabel i,j) g := by
  have he : J sInv (conjLabel i,j) = J s (conjLabel i,j) := by
    rw [hinverts]
    simpa only [hlabels] using horbit s (conjLabel i,j)
  exact (hSV i j g).trans (congrArg (fun chi : Irr G => chi g) he)
end Inverter

section Census
variable {G I : Type} [Group G]
  (series : Set (Irr G)) (e : (I × Fin 3) ≃ series)
  (conjLabel : I → I) (bad : Bool → I)
  (hconj : ∀ i j g, star ((e (i,j)).val g) = (e (conjLabel i,j)).val g)
  (hbad : ∀ i, conjLabel i ≠ i ↔ ∃ b, i = bad b)

include hconj in
theorem canonical_real_iff (i : I) (j : Fin 3) :
    IsReal (e (i,j)).val ↔ conjLabel i = i := by
  constructor
  · intro h
    have he : (e (conjLabel i,j)).val = (e (i,j)).val := by
      apply Irr.ext
      intro g
      exact (hconj i j g).symm.trans (h g)
    exact congrArg Prod.fst (e.injective (Subtype.ext he))
  · intro h g
    simpa only [h] using hconj i j g

include hconj hbad in
theorem canonical_nonreal_iff (i : I) (j : Fin 3) :
    ¬ IsReal (e (i,j)).val ↔ ∃ b, i = bad b := by
  rw [canonical_real_iff series e conjLabel hconj]
  exact hbad i

def Nonreal := {chi : series // ¬ IsReal chi.val}
def NonrealCuspidal (cuspidal : Irr G → Prop) :=
  {chi : series // ¬ IsReal chi.val ∧ cuspidal chi.val}
def NonrealNoncuspidal (cuspidal : Irr G → Prop) :=
  {chi : series // ¬ IsReal chi.val ∧ ¬ cuspidal chi.val}

variable (hbadInj : Function.Injective bad)

include hconj hbad hbadInj in
theorem original_nonreal_six : Nat.card (Nonreal series) = 6 := by
  classical
  let f : Bool × Fin 3 → Nonreal series := fun p =>
    ⟨e (bad p.1,p.2),
      (canonical_nonreal_iff series e conjLabel bad hconj hbad _ _).mpr ⟨p.1,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      have he := e.injective (congrArg Subtype.val hpq)
      exact Prod.ext (hbadInj (congrArg Prod.fst he))
        (congrArg (fun x : I × Fin 3 => x.2) he)
    · intro chi
      obtain ⟨⟨i,j⟩,he⟩ := e.surjective chi.val
      have hn : ¬ IsReal (e (i,j)).val := by simpa only [he] using chi.property
      obtain ⟨b,hb⟩ := (canonical_nonreal_iff series e conjLabel bad hconj hbad i j).mp hn
      refine ⟨(b,j), Subtype.ext ?_⟩
      simpa only [f, hb] using he
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  norm_num [Nat.card_eq_fintype_card] at hc
  exact hc.symm

variable (cuspidal : Irr G → Prop) (cuspidalE6 : I → Prop)
  (hcusp : ∀ i j, cuspidal (e (i,j)).val ↔ cuspidalE6 i ∧ j = 1)
  (hbadCusp : ∀ b, cuspidalE6 (bad b))

include hconj hbad hbadInj hcusp hbadCusp in
theorem original_nonreal_cuspidal_two :
    Nat.card (NonrealCuspidal series cuspidal) = 2 := by
  classical
  let f : Bool → NonrealCuspidal series cuspidal := fun b =>
    ⟨e (bad b,1),
      (canonical_nonreal_iff series e conjLabel bad hconj hbad _ _).mpr ⟨b,rfl⟩,
      (hcusp _ _).mpr ⟨hbadCusp b,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      exact hbadInj (congrArg Prod.fst (e.injective (congrArg Subtype.val h)))
    · intro chi
      obtain ⟨⟨i,j⟩,he⟩ := e.surjective chi.val
      have hn : ¬ IsReal (e (i,j)).val := by simpa only [he] using chi.property.1
      obtain ⟨b,hb⟩ := (canonical_nonreal_iff series e conjLabel bad hconj hbad i j).mp hn
      have hj : j = 1 := (hcusp i j).mp (by simpa only [he] using chi.property.2) |>.2
      refine ⟨b, Subtype.ext ?_⟩
      simpa only [f, hb, hj] using he
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  norm_num [Nat.card_eq_fintype_card] at hc
  exact hc.symm

def endpoint (b : Bool) : Fin 3 := if b then 2 else 0
theorem endpoint_ne_one (b : Bool) : endpoint b ≠ 1 := by cases b <;> decide
theorem endpoint_injective : Function.Injective endpoint := by
  intro b c h
  cases b <;> cases c <;> simp_all [endpoint]
theorem endpoint_exhausts (j : Fin 3) (h : j ≠ 1) : ∃ b, j = endpoint b := by
  fin_cases j
  · exact ⟨false,rfl⟩
  · exact False.elim (h rfl)
  · exact ⟨true,rfl⟩

include hconj hbad hbadInj hcusp hbadCusp in
theorem original_nonreal_noncuspidal_four :
    Nat.card (NonrealNoncuspidal series cuspidal) = 4 := by
  classical
  let f : Bool × Bool → NonrealNoncuspidal series cuspidal := fun p =>
    ⟨e (bad p.1,endpoint p.2),
      (canonical_nonreal_iff series e conjLabel bad hconj hbad _ _).mpr ⟨p.1,rfl⟩,
      fun h => endpoint_ne_one p.2 ((hcusp _ _).mp h).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      have he := e.injective (congrArg Subtype.val hpq)
      exact Prod.ext (hbadInj (congrArg Prod.fst he))
        (endpoint_injective (congrArg Prod.snd he))
    · intro chi
      obtain ⟨⟨i,j⟩,he⟩ := e.surjective chi.val
      have hn : ¬ IsReal (e (i,j)).val := by simpa only [he] using chi.property.1
      obtain ⟨b,hb⟩ := (canonical_nonreal_iff series e conjLabel bad hconj hbad i j).mp hn
      have hj : j ≠ 1 := by
        intro hj
        apply chi.property.2
        rw [← he]
        exact (hcusp i j).mpr ⟨by simpa only [hb] using hbadCusp b,hj⟩
      obtain ⟨c,hc⟩ := endpoint_exhausts j hj
      refine ⟨(b,c), Subtype.ext ?_⟩
      simpa only [f, hb, hc] using he
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  norm_num [Nat.card_eq_fintype_card] at hc
  exact hc.symm
end Census

section HCExhaustion
variable {G : Type} [Group G] (series : Set (Irr G)) (cuspidal : Irr G → Prop)
  (HC : Bool × Bool → Irr G) (hHC : Function.Injective HC)
  (hin : ∀ p, HC p ∈ series)
  (hreal : ∀ p, ¬ IsReal (HC p)) (hnoncusp : ∀ p, ¬ cuspidal (HC p))

include hHC hin hreal hnoncusp in
theorem original_hc_exhausts_four
    (hfour : Nat.card (NonrealNoncuspidal series cuspidal) = 4) :
    {chi | chi ∈ series ∧ ¬ IsReal chi ∧ ¬ cuspidal chi} = Set.range HC := by
  classical
  let f : Bool × Bool → NonrealNoncuspidal series cuspidal := fun p =>
    ⟨⟨HC p,hin p⟩,hreal p,hnoncusp p⟩
  have hf : Function.Injective f := by
    intro p q h
    exact hHC (congrArg (fun x : NonrealNoncuspidal series cuspidal => x.val.val) h)
  letI : Finite (NonrealNoncuspidal series cuspidal) :=
    Nat.finite_of_card_ne_zero (by rw [hfour]; decide)
  have hb : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [hfour]
    norm_num [Nat.card_eq_fintype_card])
  ext chi
  constructor
  · rintro ⟨hseries,hnr,hnc⟩
    obtain ⟨p,hp⟩ := hb.surjective ⟨⟨chi,hseries⟩,hnr,hnc⟩
    exact ⟨p,congrArg (fun x : NonrealNoncuspidal series cuspidal => x.val.val) hp⟩
  · rintro ⟨p,rfl⟩
    exact ⟨hin p,hreal p,hnoncusp p⟩
end HCExhaustion

end Feit.E8NonsplitOriginalCensusR51
