import Feit.OddDOriginalVolumeRelationsR59
import Mathlib.GroupTheory.Index

/-! The actual fixed even-volume subgroup. This frozen source remains held
on the full VolumeRelations parent and independent exact source/own review.
Signed-word coordinates refer to the SAME actual
disjoint odd blocks and faithful Clifford inclusion; no group equivalence,
fixed-point count or centre/index conclusion is an input. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalFixedVolumeCentreR59
open OddDOriginalRationalSwapR54 OddDOriginalVolumeRelationsR59

/-- Original membership, exhaustion and basis-word uniqueness. -/
structure OriginalSignedInput {H : Type*} [Group H] {s : ℕ}
    (zH : Subgroup.center H) (EH : Subgroup H)
    (volumeH : (Fin (2*s) → ZMod 2) → H) : Prop where
  mem : ∀ (b : Bool) v, (∑ i, v i) = 0 → (zH : H)^b.toNat * volumeH v ∈ EH
  exhaustive : ∀ e ∈ EH, ∃ b : Bool, ∃ v : Fin (2*s) → ZMod 2,
    (∑ i, v i) = 0 ∧ e = (zH : H)^b.toNat * volumeH v
  unique : ∀ (b c : Bool) v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    (zH : H)^b.toNat * volumeH v = (zH : H)^c.toNat * volumeH w → b = c ∧ v = w

def fixedSupports {s : ℕ} (delta : Fin (2*s) → ZMod 2) :=
  {v : Fin (2*s) → ZMod 2 // (∑ i, v i) = 0 ∧ dot delta v = 0}

def originalFixed {H : Type*} [Group H] (EH : Subgroup H) (FH : H →* H) :
    Subgroup (FH.eqLocus (MonoidHom.id H)) :=
  EH.comap (FH.eqLocus (MonoidHom.id H)).subtype

private theorem binary_power_eq_one {H : Type*} [Group H] (z : H) (hz : z ≠ 1)
    (a : ZMod 2) : z^a.val = 1 ↔ a = 0 := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    simp only [show (0 : ZMod 2).val = 0 by decide,
      show (1 : ZMod 2).val = 1 by decide, pow_zero, pow_one, hz,
      zero_ne_one, one_ne_zero, iff_self, not_false_eq_true]

private theorem central_factors_commute_iff {H : Type*} [Group H]
    (a b : Subgroup.center H) (x y : H) :
    Commute ((a : H)*x) ((b : H)*y) ↔ Commute x y := by
  have hl : ((a : H)*x)*((b : H)*y) = ((a : H)*b)*(x*y) := by
    calc
      ((a : H)*x)*((b : H)*y) = (a : H)*(x*b)*y := by simp only [mul_assoc]
      _ = (a : H)*((b : H)*x)*y := by rw [Subgroup.mem_center_iff.mp b.property x]
      _ = ((a : H)*b)*(x*y) := by simp only [mul_assoc]
  have hr : ((b : H)*y)*((a : H)*x) = ((a : H)*b)*(y*x) := by
    calc
      ((b : H)*y)*((a : H)*x) = (b : H)*(y*a)*x := by simp only [mul_assoc]
      _ = (b : H)*((a : H)*y)*x := by rw [Subgroup.mem_center_iff.mp a.property y]
      _ = ((b : H)*a)*(y*x) := by simp only [mul_assoc]
      _ = ((a : H)*b)*(y*x) := by rw [Subgroup.mem_center_iff.mp a.property (b : H)]
  change ((a : H)*x)*((b : H)*y) = ((b : H)*y)*((a : H)*x) ↔ x*y=y*x
  rw [hl, hr, mul_left_cancel_iff]

section Coordinates
variable {H A : Type*} [Group H] [Group A] {s : ℕ}
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (h : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
  (hzH : zH * zH = 1) (hz : (zH : H) ≠ 1)
  (EH : Subgroup H) (hS : OriginalSignedInput zH EH volumeH)

include h hzH hz in
private theorem signed_fixed_iff (b : Bool) (v : Fin (2*s) → ZMod 2)
    (hv : (∑ i, v i) = 0) :
    FH ((zH : H)^b.toNat * volumeH v) = (zH : H)^b.toNat * volumeH v ↔
      dot delta v = 0 := by
  rw [map_mul, map_pow,
    scalar_frobenius zH minusOne volumeH cliff generator FH FA delta h,
    volume_frobenius zH minusOne volumeH cliff generator FH FA delta h hzH v hv]
  constructor
  · intro he
    have he' : (zH : H)^(dot delta v).val * volumeH v = volumeH v := mul_left_cancel he
    have he'' : (zH : H)^(dot delta v).val = 1 := by
      exact mul_right_cancel (he'.trans (one_mul (volumeH v)).symm)
    exact (binary_power_eq_one (zH : H) hz _).mp he''
  · intro hd
    simp only [hd, ZMod.val_zero, pow_zero, one_mul]

/-- The constructed map uses literal signed words in the exact fixed subgroup. -/
def fixedCoordinateMap (bv : Bool × fixedSupports delta) : originalFixed EH FH := by
  refine ⟨⟨(zH : H)^bv.1.toNat * volumeH bv.2.val, ?_⟩, ?_⟩
  · change FH ((zH : H)^bv.1.toNat * volumeH bv.2.val) = _
    exact (signed_fixed_iff zH minusOne volumeH cliff generator FH FA delta h hzH hz
      bv.1 bv.2.val bv.2.property.1).mpr bv.2.property.2
  · exact hS.mem bv.1 bv.2.val bv.2.property.1

include h hzH hz hS in
theorem fixedCoordinateMap_bijective : Function.Bijective
    (fixedCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS) := by
  constructor
  · rintro ⟨b,v⟩ ⟨c,w⟩ he
    have hvw := congrArg (fun e : originalFixed EH FH => ((e : FH.eqLocus
      (MonoidHom.id H)) : H)) he
    have hu := hS.unique b c v.val w.val v.property.1 w.property.1 hvw
    exact Prod.ext hu.1 (Subtype.ext hu.2)
  · intro e
    obtain ⟨b,v,hv,he⟩ := hS.exhaustive ((e : FH.eqLocus (MonoidHom.id H)) : H) e.property
    have hf : FH ((e : FH.eqLocus (MonoidHom.id H)) : H) =
      ((e : FH.eqLocus (MonoidHom.id H)) : H) := e.val.property
    rw [he] at hf
    have hd := (signed_fixed_iff zH minusOne volumeH cliff generator FH FA delta h hzH hz
      b v hv).mp hf
    refine ⟨(b,⟨v,hv,hd⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he.symm

/-- This equivalence is derived from original words; it is not an input. -/
def fixedCoordinateEquiv : (Bool × fixedSupports delta) ≃ originalFixed EH FH :=
  Equiv.ofBijective
    (fixedCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS)
    (fixedCoordinateMap_bijective zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS)

include h hzH hz hS in
theorem originalFixed_finite : Finite (originalFixed EH FH) := by
  letI : Finite (fixedSupports delta) := by
    unfold fixedSupports
    infer_instance
  exact Finite.of_equiv (Bool × fixedSupports delta)
    (fixedCoordinateEquiv zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS)

include h hzH hz in
private theorem signed_commute_iff (b c : Bool) (v w : fixedSupports delta) :
    Commute ((zH : H)^b.toNat * volumeH v.val)
      ((zH : H)^c.toNat * volumeH w.val) ↔ dot v.val w.val = 0 := by
  have hc := central_factors_commute_iff (zH^b.toNat) (zH^c.toNat)
    (volumeH v.val) (volumeH w.val)
  change Commute ((zH : H)^b.toNat * volumeH v.val)
    ((zH : H)^c.toNat * volumeH w.val) ↔ _ at hc
  rw [hc, ← commutatorElement_eq_one_iff_commute,
    volume_commutator zH minusOne volumeH cliff generator FH FA delta h hzH
      v.val w.val v.property.1 w.property.1,
    binary_power_eq_one (zH : H) hz]

include h hzH hz hS in
theorem fixedCoordinate_central_iff (bv : Bool × fixedSupports delta) :
    fixedCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS bv ∈
      Subgroup.center (originalFixed EH FH) ↔
        ∀ w : fixedSupports delta, dot bv.2.val w.val = 0 := by
  constructor
  · intro hc w
    let x := fixedCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS
      (false,w)
    have he := (Subgroup.mem_center_iff.mp hc x).symm
    have heH := congrArg (fun e : originalFixed EH FH => ((e : FH.eqLocus
      (MonoidHom.id H)) : H)) he
    exact (signed_commute_iff zH minusOne volumeH cliff generator FH FA delta h hzH hz
      bv.1 false bv.2 w).mp heH
  · intro hc
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨⟨c,w⟩,rfl⟩ :=
      (fixedCoordinateMap_bijective zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS).2 x
    apply Subtype.ext
    apply Subtype.ext
    exact ((signed_commute_iff zH minusOne volumeH cliff generator FH FA delta h hzH hz
      bv.1 c bv.2 w).mpr (hc w)).eq.symm

def radicalSupports {s : ℕ} (delta : Fin (2*s) → ZMod 2) :=
  {v : fixedSupports delta // ∀ w : fixedSupports delta, dot v.val w.val = 0}

def centreCoordinateMap (bv : Bool × radicalSupports delta) :
    Subgroup.center (originalFixed EH FH) :=
  ⟨fixedCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS
      (bv.1,bv.2.val),
    (fixedCoordinate_central_iff zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS
      (bv.1,bv.2.val)).mpr bv.2.property⟩

include h hzH hz hS in
private theorem centreCoordinateMap_bijective : Function.Bijective
    (centreCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS) := by
  constructor
  · rintro ⟨b,v⟩ ⟨c,w⟩ he
    have hp := (fixedCoordinateMap_bijective zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS).1
      (congrArg Subtype.val he)
    have hb : b = c := congrArg (fun x : Bool × fixedSupports delta => x.1) hp
    have hv : v.val = w.val := congrArg (fun x : Bool × fixedSupports delta => x.2) hp
    exact Prod.ext hb (Subtype.ext hv)
  · intro x
    obtain ⟨⟨b,v⟩,he⟩ :=
      (fixedCoordinateMap_bijective zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS).2 x.val
    have hc : ∀ w : fixedSupports delta, dot v.val w.val = 0 := by
      apply (fixedCoordinate_central_iff zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS
        (b,v)).mp
      rw [he]
      exact x.property
    exact ⟨(b,⟨v,hc⟩),Subtype.ext he⟩

def centreCoordinateEquiv : (Bool × radicalSupports delta) ≃
    Subgroup.center (originalFixed EH FH) :=
  Equiv.ofBijective
    (centreCoordinateMap zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS)
    (centreCoordinateMap_bijective zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS)

end Coordinates

private theorem sum_one {s : ℕ} : (∑ _i : Fin (2*s), (1 : ZMod 2)) = 0 := by
  simp [Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]

private theorem constant_of_pairwise {s : ℕ} (hs : 0 < s)
    (v : Fin (2*s) → ZMod 2) (h : ∀ i j, v i = v j) :
    ∃ a : ZMod 2, v = fun _ => a := by
  let i : Fin (2*s) := ⟨0, by omega⟩
  exact ⟨v i, funext (fun j => h j i)⟩

private theorem case_A_radical {s : ℕ} (hs : 0 < s)
    (v : Fin (2*s) → ZMod 2) :
    (∀ w, (∑ i, w i) = 0 → dot v w = 0) ↔ ∃ a : ZMod 2, v = fun _ => a := by
  constructor
  · intro hv
    apply constant_of_pairwise hs v
    by_contra hn
    obtain ⟨w,hw,hd⟩ := exists_even_pairing_one v hn
    have hf : (0 : ZMod 2) = 1 := (hv w hw).symm.trans hd
    exact zero_ne_one hf
  · rintro ⟨a,rfl⟩ w hw
    simp [dot, ← Finset.mul_sum, hw]

private theorem case_C_pairing_witness {s : ℕ} (hs : 0 < s)
    (delta : Fin (2*s) → ZMod 2) (hd : (∑ i, delta i) = 1)
    (v : fixedSupports delta) (hv : v.val ≠ 0) :
    ∃ w : fixedSupports delta, dot v.val w.val = 1 := by
  have hn : ¬ ∀ i j, v.val i = v.val j := by
    intro hc
    obtain ⟨a,ha⟩ := constant_of_pairwise hs v.val hc
    have he : a = 0 := by
      have hz := v.property.2
      simpa [ha, dot, ← Finset.sum_mul, hd] using hz
    apply hv
    rw [ha, he]
    rfl
  obtain ⟨w0,hw0,hvw0⟩ := exists_even_pairing_one v.val hn
  let a := dot delta w0
  let w : Fin (2*s) → ZMod 2 := fun i => w0 i + a
  have hw : (∑ i, w i) = 0 := by
    simp [w, Finset.sum_add_distrib, hw0, Nat.cast_mul,
      show (2 : ZMod 2) = 0 by decide]
  have hdw : dot delta w = 0 := by
    have haa : a + a = 0 := (by decide : ∀ b : ZMod 2, b+b=0) a
    simpa [dot, w, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hd, a] using haa
  refine ⟨⟨w,hw,hdw⟩, ?_⟩
  simpa [dot, w, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    v.property.1] using hvw0

private def sumMap (s : ℕ) : (Fin (2*s) → ZMod 2) →+ ZMod 2 where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

private def pairingMap {s : ℕ} (delta : Fin (2*s) → ZMod 2) :
    (sumMap s).ker →+ ZMod 2 where
  toFun v := dot delta v.val
  map_zero' := by simp [dot]
  map_add' v w := by simp [dot, mul_add, Finset.sum_add_distrib]

private theorem kernel_card_two {G : Type*} [AddGroup G]
    (f : G →+ ZMod 2) (hf : Function.Surjective f) :
    Nat.card f.ker * 2 = Nat.card G := by
  have hr : Nat.card f.range = 2 := by
    rw [f.range_eq_top_of_surjective hf]
    calc
      Nat.card (⊤ : AddSubgroup (ZMod 2)) = Nat.card (ZMod 2) :=
        Nat.card_congr (Equiv.Set.univ _)
      _ = 2 := Nat.card_zmod _
  simpa only [AddSubgroup.index_ker, hr] using f.ker.card_mul_index

private theorem even_card_factor {s : ℕ} (hs : 0 < s) :
    Nat.card (sumMap s).ker * 2 = 2^(2*s) := by
  have hf : Function.Surjective (sumMap s) := by
    intro a
    let i : Fin (2*s) := ⟨0, by omega⟩
    refine ⟨fun j => if j = i then a else 0, ?_⟩
    simp [sumMap]
  have he := kernel_card_two (sumMap s) hf
  simpa [Nat.card_fun, Nat.card_zmod] using he

private def supportsKernelEquiv {s : ℕ} (delta : Fin (2*s) → ZMod 2) :
    fixedSupports delta ≃ (pairingMap delta).ker where
  toFun v := ⟨⟨v.val,v.property.1⟩,v.property.2⟩
  invFun v := ⟨v.val.val,v.val.property,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem case_C_card_factor {s : ℕ} (hs : 0 < s)
    (delta : Fin (2*s) → ZMod 2) (hd : (∑ i, delta i) = 1) :
    Nat.card (fixedSupports delta) * 2 = Nat.card (sumMap s).ker := by
  have hn : ¬ ∀ i j, delta i = delta j := by
    intro hc
    obtain ⟨a,ha⟩ := constant_of_pairwise hs delta hc
    have he : (∑ i, delta i) = 0 := by
      simp [ha, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
    exact zero_ne_one (he.symm.trans hd)
  obtain ⟨w,hw,hdw⟩ := exists_even_pairing_one delta hn
  have hf : Function.Surjective (pairingMap delta) := by
    intro a
    have ha : a = 0 ∨ a = 1 := (by decide : ∀ b : ZMod 2, b=0 ∨ b=1) a
    rcases ha with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨⟨w,hw⟩,hdw⟩
  rw [Nat.card_congr (supportsKernelEquiv delta)]
  exact kernel_card_two (pairingMap delta) hf

private def caseASupportEquiv {s : ℕ} (delta : Fin (2*s) → ZMod 2)
    (a : ZMod 2) (hd : delta = fun _ => a) :
    fixedSupports delta ≃ (sumMap s).ker where
  toFun v := ⟨v.val,v.property.1⟩
  invFun v := ⟨v.val,v.property,by
    have hv : (∑ i, v.val i) = 0 := v.property
    simp [hd, dot, ← Finset.mul_sum, hv]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def constantRadical {s : ℕ} (delta : Fin (2*s) → ZMod 2)
    (a : ZMod 2) (hd : delta = fun _ => a) (b : ZMod 2) : radicalSupports delta := by
  have hb : (∑ _i : Fin (2*s), b) = 0 := by
    simp [Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  refine ⟨⟨fun _ => b,hb,?_⟩,?_⟩
  · change (∑ i : Fin (2*s), delta i * b) = 0
    rw [hd, ← Finset.mul_sum, hb, mul_zero]
  · intro w
    simp [dot, ← Finset.mul_sum, w.property.1]

private theorem constantRadical_bijective {s : ℕ} (hs : 0 < s)
    (delta : Fin (2*s) → ZMod 2) (a : ZMod 2) (hd : delta = fun _ => a) :
    Function.Bijective (constantRadical delta a hd) := by
  constructor
  · intro b c he
    let i : Fin (2*s) := ⟨0,by omega⟩
    exact congrArg (fun v : radicalSupports delta => v.val.val i) he
  · intro v
    have hv : ∀ w : Fin (2*s) → ZMod 2, (∑ i, w i) = 0 → dot v.val.val w = 0 := by
      intro w hw
      have hdw : dot delta w = 0 := by simp [hd, dot, ← Finset.mul_sum, hw]
      exact v.property ⟨w,hw,hdw⟩
    obtain ⟨b,hb⟩ := (case_A_radical hs v.val.val).mp hv
    refine ⟨b,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hb.symm

private def caseARadicalEquiv {s : ℕ} (hs : 0 < s)
    (delta : Fin (2*s) → ZMod 2) (a : ZMod 2) (hd : delta = fun _ => a) :
    ZMod 2 ≃ radicalSupports delta :=
  Equiv.ofBijective (constantRadical delta a hd) (constantRadical_bijective hs delta a hd)

private def zeroRadical {s : ℕ} (delta : Fin (2*s) → ZMod 2) : radicalSupports delta :=
  ⟨⟨0,by simp,by simp [dot]⟩,by intro w; simp [dot]⟩

private theorem zeroRadical_bijective {s : ℕ} (hs : 0 < s)
    (delta : Fin (2*s) → ZMod 2) (hd : (∑ i, delta i) = 1) :
    Function.Bijective (fun _ : PUnit.{1} => zeroRadical delta) := by
  constructor
  · intro x y _
    exact Subsingleton.elim x y
  · intro v
    have hv : v.val.val = 0 := by
      by_contra hn
      obtain ⟨w,hw⟩ := case_C_pairing_witness hs delta hd v.val hn
      exact zero_ne_one ((v.property w).symm.trans hw)
    refine ⟨PUnit.unit,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hv.symm

private def caseCRadicalEquiv {s : ℕ} (hs : 0 < s)
    (delta : Fin (2*s) → ZMod 2) (hd : (∑ i, delta i) = 1) :
    PUnit.{1} ≃ radicalSupports delta :=
  Equiv.ofBijective (fun _ => zeroRadical delta) (zeroRadical_bijective hs delta hd)

private theorem power_index {s : ℕ} (hs : 0 < s) :
    4 * (2^(s-1))^2 = 2^(2*s) := by
  have he : 2*s = (s-1)*2+2 := by omega
  rw [he, pow_add, pow_mul]
  norm_num [mul_comm]

section OriginalCentre
variable {H A : Type*} [Group H] [Group A] {s : ℕ}
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (h : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
  (hzH : zH * zH = 1) (hz : (zH : H) ≠ 1)
  (EH : Subgroup H) (hS : OriginalSignedInput zH EH volumeH)

include h hzH hz hS in
private theorem fixed_card : Nat.card (originalFixed EH FH) = 2 * Nat.card (fixedSupports delta) := by
  rw [← Nat.card_congr
    (fixedCoordinateEquiv zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS),
    Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

include h hzH hz hS in
private theorem centre_card : Nat.card (Subgroup.center (originalFixed EH FH)) =
    2 * Nat.card (radicalSupports delta) := by
  rw [← Nat.card_congr
    (centreCoordinateEquiv zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS),
    Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

include h hzH hz hS in
/-- Case A: original constant determinant signs give the full four-element
centre and the required square index of the SAME fixed even-volume subgroup. -/
theorem case_A_centre_index (hs : 0 < s) (a : ZMod 2) (hd : delta = fun _ => a) :
    Nat.card (originalFixed EH FH) = 2^(2*s) ∧
    Nat.card (Subgroup.center (originalFixed EH FH)) = 4 ∧
    (Subgroup.center (originalFixed EH FH)).index = (2^(s-1))^2 := by
  have htotal : Nat.card (originalFixed EH FH) = 2^(2*s) := by
    rw [fixed_card zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS,
      Nat.card_congr (caseASupportEquiv delta a hd), mul_comm]
    exact even_card_factor hs
  have hcentre : Nat.card (Subgroup.center (originalFixed EH FH)) = 4 := by
    rw [centre_card zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS,
      ← Nat.card_congr (caseARadicalEquiv hs delta a hd), Nat.card_zmod]
  refine ⟨htotal,hcentre,?_⟩
  have hi := (Subgroup.center (originalFixed EH FH)).card_mul_index
  rw [hcentre,htotal] at hi
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (hi.trans (power_index hs).symm)

include h hzH hz hS in
/-- Case C: original odd determinant sum gives the two-element centre and the
same square index. No fixed-omega regular-quotient specialization is used. -/
theorem case_C_centre_index (hs : 0 < s) (hd : (∑ i, delta i) = 1) :
    Nat.card (originalFixed EH FH) * 2 = 2^(2*s) ∧
    Nat.card (Subgroup.center (originalFixed EH FH)) = 2 ∧
    (Subgroup.center (originalFixed EH FH)).index = (2^(s-1))^2 := by
  have htotal : Nat.card (originalFixed EH FH) * 2 = 2^(2*s) := by
    rw [fixed_card zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS,
      mul_assoc, case_C_card_factor hs delta hd, mul_comm]
    exact even_card_factor hs
  have hcentre : Nat.card (Subgroup.center (originalFixed EH FH)) = 2 := by
    rw [centre_card zH minusOne volumeH cliff generator FH FA delta h hzH hz EH hS,
      ← Nat.card_congr (caseCRadicalEquiv hs delta hd)]
    simp [Nat.card_eq_fintype_card]
  refine ⟨htotal,hcentre,?_⟩
  have hi := (Subgroup.center (originalFixed EH FH)).card_mul_index
  rw [hcentre] at hi
  have hi4 : 4 * (Subgroup.center (originalFixed EH FH)).index = 2^(2*s) := by
    calc
      4 * (Subgroup.center (originalFixed EH FH)).index =
        (2 * (Subgroup.center (originalFixed EH FH)).index) * 2 := by omega
      _ = Nat.card (originalFixed EH FH) * 2 := by rw [hi]
      _ = 2^(2*s) := htotal
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (hi4.trans (power_index hs).symm)

end OriginalCentre

end Feit.OddDOriginalFixedVolumeCentreR59
