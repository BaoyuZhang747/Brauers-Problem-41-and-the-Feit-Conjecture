import Feit.OddDOriginalComponentTwistsR55

/-! Original Case C (tau=1) fixed components from the SAME orthogonal words.
The two reflections and exchange are the designated original basis operators.
Their faithful SO-centralizer inclusion and actual four-word component atlas
remain original-model applicability. The outer reflection stays in O, never
silently in SO or its component quotient. Aggregate component Frobenius and
fixed-cardinality conclusions are derived here. No GM/Lang input is used.
This dual fixed-component group is distinct from the primal central
coinvariants, even though both have order two. Cusp/packet/actor joins remain.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalCaseCFixedComponentsR67
open OddDOriginalComponentTwistsR55

private theorem conjugate_of_commute {O : Type*} [Group O] {a b : O}
    (h : Commute a b) : MulAut.conj a b = b := by
  rw [MulAut.conj_apply, h.eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem conjugate_mul {O : Type*} [Group O] (a b v : O) :
    MulAut.conj (a*b) v = MulAut.conj a (MulAut.conj b v) := by
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem original_reflection_words {O : Type*} [Group O]
    (r m e : O) (oddC : Bool)
    (hr : r*r=1) (hm : m*m=1) (he : e*e=1) (hrm : Commute r m)
    (hswap : e*r*e⁻¹=m) :
    let k := r*m
    let g := if oddC then e*r else e
    k*k=1 ∧ Commute k g ∧ g*g=(if oddC then k else 1) ∧
      MulAut.conj r k=k ∧ MulAut.conj r g=k*g := by
  intro k g
  have hri : r⁻¹=r := inv_eq_of_mul_eq_one_right hr
  have hei : e⁻¹=e := inv_eq_of_mul_eq_one_right he
  have her : e*r=m*e := mul_inv_eq_iff_eq_mul.mp hswap
  have hem : e*m=r*e := by
    calc
      e*m = e*(e*r*e⁻¹) := congrArg (e*·) hswap.symm
      _ = r*e := by simp only [← mul_assoc, he, one_mul, hei]
  have hek : Commute e k := by
    change e*(r*m)=(r*m)*e
    calc
      e*(r*m) = (e*r)*m := (mul_assoc _ _ _).symm
      _ = (m*e)*m := congrArg (·*m) her
      _ = m*(e*m) := mul_assoc _ _ _
      _ = m*(r*e) := congrArg (m*·) hem
      _ = (m*r)*e := (mul_assoc _ _ _).symm
      _ = (r*m)*e := congrArg (·*e) hrm.eq.symm
  have hrk : Commute r k := (Commute.refl r).mul_right hrm
  have hkk : k*k=1 := by
    change (r*m)*(r*m)=1
    calc
      (r*m)*(r*m) = (r*r)*(m*m) := hrm.symm.mul_mul_mul_comm r m
      _ = 1 := by rw [hr,hm,one_mul]
  have hkg : Commute k g := by
    cases oddC
    · exact hek.symm
    · exact hek.symm.mul_right hrk.symm
  have hgg : g*g=(if oddC then k else 1) := by
    cases oddC
    · exact he
    · change (e*r)*(e*r)=r*m
      calc
        (e*r)*(e*r) = ((e*r)*e)*r := by simp only [mul_assoc]
        _ = ((m*e)*e)*r := congrArg (fun z => (z*e)*r) her
        _ = m*r := by rw [mul_assoc m e e,he,mul_one]
        _ = r*m := hrm.eq.symm
  have hre : MulAut.conj r e=k*e := by
    change r*e*r⁻¹=(r*m)*e
    rw [hri, mul_assoc, her, ← mul_assoc]
  have hrg : MulAut.conj r g=k*g := by
    cases oddC
    · exact hre
    · change MulAut.conj r (e*r)=k*(e*r)
      rw [map_mul,hre,conjugate_of_commute (Commute.refl r),mul_assoc]
  exact ⟨hkk,hkg,hgg,conjugate_of_commute hrk,hrg⟩

private theorem component_word_commutes {A : Type*} [Group A]
    (k g : A) (hkg : Commute k g) (bits : Bool × Bool) :
    Commute (componentWord k g bits) k ∧
      Commute (componentWord k g bits) g := by
  rcases bits with ⟨x,y⟩
  cases x <;> cases y
  · simpa [componentWord] using And.intro (Commute.one_left k) (Commute.one_left g)
  · simpa [componentWord] using And.intro hkg.symm (Commute.refl g)
  · simpa [componentWord] using And.intro (Commute.refl k) hkg
  · simpa [componentWord] using And.intro
      ((Commute.refl k).mul_left hkg.symm) (hkg.mul_left (Commute.refl g))

private theorem fixed_components_two {A : Type*} [Group A]
    (k g : A) (F : A →* A)
    (hcoordinates : Function.Bijective (componentWord k g))
    (hkk : k*k=1) (hFk : F k=k) (hFg : F g=k*g) :
    (∀ a, F a=a ↔ a=1 ∨ a=k) ∧
      Nat.card (F.eqLocus (MonoidHom.id A))=2 := by
  classical
  have hk : k≠1 := by
    intro hk
    have hb := hcoordinates.1 (show componentWord k g (true,false)=
        componentWord k g (false,false) by simp [componentWord,hk])
    have ht : true=false := congrArg Prod.fst hb
    cases ht
  have hkg : k*g≠g := by
    intro h
    apply hk
    exact mul_right_cancel (h.trans (one_mul g).symm)
  have hfix : ∀ a, F a=a ↔ a=1 ∨ a=k := by
    intro a
    constructor
    · intro ha
      obtain ⟨⟨x,y⟩,hxy⟩ := hcoordinates.2 a
      subst a
      cases x <;> cases y
      · exact Or.inl (by simp [componentWord])
      · exact False.elim (hkg (by simpa [componentWord,hFg] using ha))
      · exact Or.inr (by simp [componentWord])
      · have h : g=k*g := by
          simpa [componentWord,map_mul,hFk,hFg,← mul_assoc,hkk] using ha
        exact False.elim (hkg h.symm)
    · rintro (rfl|rfl)
      · exact map_one F
      · exact hFk
  let f : Bool → F.eqLocus (MonoidHom.id A) := fun b =>
    ⟨if b then k else 1, by
      change F (if b then k else 1) = (if b then k else 1)
      cases b
      · exact map_one F
      · exact hFk⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hv := congrArg Subtype.val hab
      cases a <;> cases b
      · rfl
      · exact False.elim (hk (by simpa [f] using hv.symm))
      · exact False.elim (hk (by simpa [f] using hv))
      · rfl
    · intro a
      rcases (hfix a.val).mp a.property with h|h
      · exact ⟨false,Subtype.ext (by simpa [f] using h.symm)⟩
      · exact ⟨true,Subtype.ext (by simpa [f] using h.symm)⟩
  refine ⟨hfix,?_⟩
  calc
    Nat.card (F.eqLocus (MonoidHom.id A))=Nat.card Bool :=
      (Nat.card_congr (Equiv.ofBijective f hf)).symm
    _ = 2 := by rw [Nat.card_eq_fintype_card]; decide

/-- SAME actual Case C fixed component group, from primitive reflections and
baseline/twisted Frobenius. All aggregate word/F/fixed-count results are proved.
The four-word component atlas remains the original centralizer-model binding. -/
theorem original_case_C_fixed_components
    {O R A : Type*} [Group O] [Group R] [Group A]
    (i : R →* O) (hi : Function.Injective i) (pi : R →* A)
    (r m e : O) (oddC : Bool) (kR gR : R)
    (hik : i kR=r*m) (hig : i gR=(if oddC then e*r else e))
    (hr : r*r=1) (hm : m*m=1) (he : e*e=1) (hrm : Commute r m)
    (hswap : e*r*e⁻¹=m)
    (Fbase : O →* O) (hFr : Fbase r=r) (hFm : Fbase m=m) (hFe : Fbase e=e)
    (FR : R →* R) (FA : A →* A) (x y : Bool)
    (hFR : ∀ a : R, i (FR a)=
      MulAut.conj (componentWord (i kR) (i gR) (x,y)*r) (Fbase (i a)))
    (hFA : ∀ a : R, FA (pi a)=pi (FR a))
    (hcoordinates : Function.Bijective (componentWord (pi kR) (pi gR))) :
    kR*kR=1 ∧ Commute kR gR ∧ gR*gR=(if oddC then kR else 1) ∧
      FA (pi kR)=pi kR ∧ FA (pi gR)=pi kR*pi gR ∧
      (∀ a : A, FA a=a ↔ a=1 ∨ a=pi kR) ∧
      Nat.card (FA.eqLocus (MonoidHom.id A))=2 := by
  obtain ⟨hkk,hkg,hgg,hrk,hrg⟩ := original_reflection_words r m e oddC hr hm he hrm hswap
  have hkkR : kR*kR=1 := by
    apply hi
    simpa only [map_mul,map_one,hik] using hkk
  have hkgO : Commute (i kR) (i gR) := by simpa only [hik,hig] using hkg
  have hkgR : Commute kR gR := by
    apply hi
    simpa only [map_mul] using hkgO.eq
  have hggR : gR*gR=(if oddC then kR else 1) := by
    apply hi
    cases oddC <;> simpa only [Bool.false_eq_true,if_false,if_true,map_mul,
      map_one,hik,hig] using hgg
  have hFbk : Fbase (i kR)=i kR := by rw [hik,map_mul,hFr,hFm]
  have hFbg : Fbase (i gR)=i gR := by
    rw [hig]
    cases oddC <;> simp only [Bool.false_eq_true,if_false,if_true,map_mul,hFr,hFe]
  have hrki : MulAut.conj r (i kR)=i kR := by simpa only [hik] using hrk
  have hrgi : MulAut.conj r (i gR)=i kR*i gR := by simpa only [hik,hig] using hrg
  obtain ⟨hwk,hwg⟩ := component_word_commutes (i kR) (i gR) hkgO (x,y)
  have hFRk : FR kR=kR := by
    apply hi
    rw [hFR,hFbk,conjugate_mul,hrki,conjugate_of_commute hwk]
  have hFRg : FR gR=kR*gR := by
    apply hi
    rw [hFR,hFbg,conjugate_mul,hrgi,map_mul,
      conjugate_of_commute hwk,conjugate_of_commute hwg,map_mul]
  have hFAk : FA (pi kR)=pi kR := by rw [hFA,hFRk]
  have hFAg : FA (pi gR)=pi kR*pi gR := by rw [hFA,hFRg,map_mul]
  have hkkA : pi kR*pi kR=1 := by rw [← map_mul,hkkR,map_one]
  obtain ⟨hfix,hcard⟩ := fixed_components_two (pi kR) (pi gR) FA
    hcoordinates hkkA hFAk hFAg
  exact ⟨hkkR,hkgR,hggR,hFAk,hFAg,hfix,hcard⟩

end Feit.OddDOriginalCaseCFixedComponentsR67
