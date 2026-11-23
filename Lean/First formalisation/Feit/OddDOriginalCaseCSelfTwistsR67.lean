import Feit.OddDOriginalCaseCFixedComponentsR67

/-! The original tau=1, y=1 Case C self-twist calculation. The SAME C4
orthogonal words determine the literal rational component subgroup. The label
is ONE orthogonal cusp over q^2 and one type-A label. Its standard normalized
symbol has rows (range(2*n),empty); the published ordinary graph2 rule applies
in both split and nonsplit forms. Actual normalized symbol/factor/pullback
identifications remain explicit applicability, including split iff c+1 even.

The scalar map is the canonical GM2.6.20 map at the SAME semisimple lift and
actual quotient-dual convention. Its raw commutator formula, rational-series
criterion and uniform image law are used, not a selected self-twist outcome.
The Jordan family is the SAME component-equivariant choice throughout. An
attachment to a different previously chosen family still needs the retained
full uniform-projection/torus comparison. No packet/actor conclusion here.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalCaseCSelfTwistsR67
open OddDOriginalComponentTwistsR55 OddDOriginalCaseCFixedComponentsR67

private theorem cusp_graph_fixed {L : Type*} (rows : L → Finset ℕ × Finset ℕ)
    (graph : L → L) (cusp : L) (n : ℕ) (hn : 2 ≤ n)
    (hrows : rows cusp=(Finset.range (2*n),∅))
    (hgraph : ∀ label, (rows label).1≠(rows label).2 → graph label=label) :
    graph cusp=cusp := by
  apply hgraph cusp
  rw [hrows]
  change Finset.range (2*n) ≠ ∅
  intro h
  have hpos : 0<2*n := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) hn)
  have hz : 0 ∈ Finset.range (2*n) := Finset.mem_range.mpr hpos
  rw [h] at hz
  exact Finset.notMem_empty 0 hz

private theorem same_commutator_conjugation {D : Type*} [Group D]
    (x s z : D) (hz : ∀ d : D, Commute z d)
    (hcomm : x⁻¹*s⁻¹*x*s=z) : x*s*x⁻¹=z*s := by
  apply mul_inv_eq_iff_eq_mul.mpr
  calc
    x*s = (s*x)*(x⁻¹*s⁻¹*x*s) := by
      simp only [mul_assoc,mul_inv_cancel_left]
    _ = (s*x)*z := congrArg ((s*x)*·) hcomm
    _ = z*(s*x) := (hz (s*x)).eq.symm
    _ = (z*s)*x := (mul_assoc _ _ _).symm

private theorem component_twist {B L J Z D : Type*} {G : Type}
    [Group B] [MulAction B (L×J)] [Group Z] [Group D] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (iota : Z →* D) (F : MulAut D) (s : D)
    (lineEquiv : Z ≃* (G⧸N →* ℂˣ)) (scalar : B →* Z)
    (representative : B → D) (character : D → (L×J) → Irr G)
    (label : L×J) (hlabel : ∀ a : B, a•label=label)
    (hiota : ∀ z d, Commute (iota z) d)
    (hfixed : ∀ a, F (representative a)=representative a)
    (hcomm : ∀ a, (representative a)⁻¹*s⁻¹*representative a*s=iota (scalar a))
    (hconjugation : ∀ a, F (representative a)=representative a → ∀ label,
      character (representative a*s*(representative a)⁻¹) (a•label)=
        character s label)
    (hcentral : ∀ z label g,
      character (iota z*s) label g=
        (lineEquiv z (QuotientGroup.mk' N g) : ℂ)*character s label g)
    (a : B) :
    (character s label).twist ((lineEquiv (scalar a)).comp (QuotientGroup.mk' N))=
      character s label := by
  have hc := same_commutator_conjugation (representative a) s (iota (scalar a))
    (hiota (scalar a)) (hcomm a)
  have hj := hconjugation a (hfixed a) label
  rw [hc,hlabel a] at hj
  apply Irr.ext
  intro g
  rw [Irr.twist_apply]
  exact (hcentral (scalar a) label g).symm.trans
    (congrArg (fun chi : Irr G => chi g) hj)

private theorem selftwists_of_fixed_label {B L J Z D : Type*} {G : Type}
    [Group B] [MulAction B (L×J)] [Group Z] [Group D] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (iota : Z →* D) (F : MulAut D) (s : D)
    (lineEquiv : Z ≃* (G⧸N →* ℂˣ)) (scalar : B →* Z)
    (representative : B → D) (character : D → (L×J) → Irr G)
    (label : L×J) (hlabel : ∀ a : B, a•label=label)
    (hiota : ∀ z d, Commute (iota z) d)
    (hfixed : ∀ a, F (representative a)=representative a)
    (hcomm : ∀ a, (representative a)⁻¹*s⁻¹*representative a*s=iota (scalar a))
    (hconjugation : ∀ a, F (representative a)=representative a → ∀ label,
      character (representative a*s*(representative a)⁻¹) (a•label)=
        character s label)
    (hcentral : ∀ z label g,
      character (iota z*s) label g=
        (lineEquiv z (QuotientGroup.mk' N g) : ℂ)*character s label g)
    (hclass : ∀ z label,
      (character s label).twist ((lineEquiv z).comp (QuotientGroup.mk' N))=
        character s label → ∃ u : D, F u=u ∧ u*(iota z*s)*u⁻¹=s)
    (himage : ∀ z : Z,
      (∃ u : D, F u=u ∧ u*(iota z*s)*u⁻¹=s) → ∃ a : B, scalar a=z)
    (hscalar : Function.Injective scalar) :
    (∀ z : Z, (character s label).twist
      ((lineEquiv z).comp (QuotientGroup.mk' N))=character s label ↔
        ∃ a : B, scalar a=z) ∧
      Nat.card {ell : G⧸N →* ℂˣ //
        (character s label).twist (ell.comp (QuotientGroup.mk' N))=
          character s label}=Nat.card B := by
  classical
  have htwist := component_twist N iota F s lineEquiv scalar representative
    character label hlabel hiota hfixed hcomm hconjugation hcentral
  have hiff : ∀ z : Z, (character s label).twist
      ((lineEquiv z).comp (QuotientGroup.mk' N))=character s label ↔
        ∃ a : B, scalar a=z := by
    intro z
    constructor
    · intro hz
      exact himage z (hclass z label hz)
    · rintro ⟨a,rfl⟩
      exact htwist a
  let target := {ell : G⧸N →* ℂˣ //
    (character s label).twist (ell.comp (QuotientGroup.mk' N))=character s label}
  let f : B → target := fun a => ⟨lineEquiv (scalar a),htwist a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hscalar (lineEquiv.injective (congrArg Subtype.val hab))
    · intro ell
      have he : (character s label).twist
          ((lineEquiv (lineEquiv.symm ell.val)).comp (QuotientGroup.mk' N))=
            character s label := by
        simpa only [lineEquiv.apply_symm_apply] using ell.property
      obtain ⟨a,ha⟩ := (hiff (lineEquiv.symm ell.val)).mp he
      refine ⟨a,Subtype.ext ?_⟩
      exact (congrArg lineEquiv ha).trans (lineEquiv.apply_symm_apply ell.val)
  exact ⟨hiff,(Nat.card_congr (Equiv.ofBijective f hf)).symm⟩

/-- Actual Case C, y=1: the single q² cusp and its type-A companion are fixed
by every rational component, and the SAME Jordan character has exactly two
quotient-linear self-twists. The scalar-image equivalence is derived uniformly.
The standard normalized-symbol and actual group-model dictionaries are inputs;
no fixedness, self-twist count or packet conclusion is supplied. -/
theorem original_case_C_selftwists
    {O R A : Type*} [Group O] [Group R] [Group A]
    (i : R →* O) (hi : Function.Injective i) (pi : R →* A)
    (r m e : O) (oddC : Bool) (kR gR : R)
    (hik : i kR=r*m) (hig : i gR=(if oddC then e*r else e))
    (hr : r*r=1) (hm : m*m=1) (he : e*e=1) (hrm : Commute r m)
    (hswap : e*r*e⁻¹=m)
    (Fbase : O →* O) (hFr : Fbase r=r) (hFm : Fbase m=m) (hFe : Fbase e=e)
    (FR : R →* R) (FA : A →* A) (x : Bool)
    (hFR : ∀ a : R, i (FR a)=
      MulAut.conj (componentWord (i kR) (i gR) (x,true)*r) (Fbase (i a)))
    (hFA : ∀ a : R, FA (pi a)=pi (FR a))
    (hcoordinates : Function.Bijective (componentWord (pi kR) (pi gR)))
    {L J : Type*} [MulAction (FA.eqLocus (MonoidHom.id A)) (L×J)]
    (rows : L → Finset ℕ × Finset ℕ) (graph : L → L)
    (cusp : L) (staircase : J) (n : ℕ) (hn : 2 ≤ n)
    (hrows : rows cusp=(Finset.range (2*n),∅))
    (hgraph : ∀ label, (rows label).1≠(rows label).2 → graph label=label)
    (hk : ∀ a : FA.eqLocus (MonoidHom.id A), (a : A)=pi kR →
      ∀ u : L, ∀ t : J, a•(u,t)=(graph u,t))
    {Z D : Type*} {G : Type} [Group Z] [Group D] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (iota : Z →* D) (F : MulAut D) (s : D)
    (lineEquiv : Z ≃* (G⧸N →* ℂˣ))
    (scalar : FA.eqLocus (MonoidHom.id A) →* Z)
    (representative : FA.eqLocus (MonoidHom.id A) → D)
    (character : D → (L×J) → Irr G)
    (hiota : ∀ z d, Commute (iota z) d)
    (hfixed : ∀ a, F (representative a)=representative a)
    (hcomm : ∀ a, (representative a)⁻¹*s⁻¹*representative a*s=iota (scalar a))
    (hconjugation : ∀ a, F (representative a)=representative a → ∀ label,
      character (representative a*s*(representative a)⁻¹) (a•label)=
        character s label)
    (hcentral : ∀ z label g,
      character (iota z*s) label g=
        (lineEquiv z (QuotientGroup.mk' N g) : ℂ)*character s label g)
    (hclass : ∀ z label,
      (character s label).twist ((lineEquiv z).comp (QuotientGroup.mk' N))=
        character s label → ∃ u : D, F u=u ∧ u*(iota z*s)*u⁻¹=s)
    (himage : ∀ z : Z,
      (∃ u : D, F u=u ∧ u*(iota z*s)*u⁻¹=s) →
        ∃ a : FA.eqLocus (MonoidHom.id A), scalar a=z)
    (hscalar : Function.Injective scalar) :
    graph cusp=cusp ∧
      (∀ a : FA.eqLocus (MonoidHom.id A), a•(cusp,staircase)=(cusp,staircase)) ∧
      (∀ z : Z, (character s (cusp,staircase)).twist
        ((lineEquiv z).comp (QuotientGroup.mk' N))=character s (cusp,staircase) ↔
          ∃ a : FA.eqLocus (MonoidHom.id A), scalar a=z) ∧
      Nat.card {ell : G⧸N →* ℂˣ //
        (character s (cusp,staircase)).twist (ell.comp (QuotientGroup.mk' N))=
          character s (cusp,staircase)}=2 := by
  obtain ⟨_,_,_,_,_,hfix,hcard⟩ := original_case_C_fixed_components
    i hi pi r m e oddC kR gR hik hig hr hm he hrm hswap Fbase hFr hFm hFe
    FR FA x true hFR hFA hcoordinates
  have hcusp := cusp_graph_fixed rows graph cusp n hn hrows hgraph
  have hlabel : ∀ a : FA.eqLocus (MonoidHom.id A),
      a•(cusp,staircase)=(cusp,staircase) := by
    intro a
    rcases (hfix a.val).mp a.property with ha|ha
    · have ha1 : a=1 := Subtype.ext ha
      rw [ha1,one_smul]
    · rw [hk a ha cusp staircase,hcusp]
  obtain ⟨hiff,hcount⟩ := selftwists_of_fixed_label N iota F s lineEquiv scalar
    representative character (cusp,staircase) hlabel hiota hfixed hcomm
    hconjugation hcentral hclass himage hscalar
  exact ⟨hcusp,hlabel,hiff,hcount.trans hcard⟩

end Feit.OddDOriginalCaseCSelfTwistsR67
