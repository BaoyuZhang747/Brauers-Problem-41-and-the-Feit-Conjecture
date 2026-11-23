import Feit.OddDOriginalSpinFamilyR58
import Feit.CentralCharacter
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The finite fourth-power laws on the SAME original Case-B subgroup and centre.

The Clifford input is interpreted only at the actual Clifford unit group and
faithful Spin inclusion. Odd block volumes stay in Clifford units; only their
even ordered products are identified with the supplied Spin volumes. In the
repeated-parts branch, the index enumerates ALL rational odd blocks after the
multiplicity-two spaces have been split, not just the multiplicity-one subset.
Individual generator squares and anticommutation are standard Clifford inputs;
the aggregate word exponent is proved below. The abstract centralizer map iC
need not be injective. Only its regular image is used, then the literal fixed
point/model square transports the result to the GIVEN B family.

Carter's full fixed-centre inclusion is a separate designated source clause,
not an inference from the algebraic centre cardinality. No finite exponent,
character-field bound, arbitrary B equivalence or model inhabitant is supplied.
Exact designated source interpretation and independent native gates remain separate. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalCliffordExponentR58
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinFamilyR58

/-- The full Carter centre inclusion, only at the designated original Spin/F. -/
def OriginalFixedCentreInput {H : Type} [Group H] (FH : H →* H) : Prop :=
  ∀ g : fixedSpin FH, g ∈ Subgroup.center (fixedSpin FH) →
    (g : H) ∈ Subgroup.center H

/-- Primitive actual Clifford multiplication and original even-word coordinates.
The dimensions and normalization refer to the SAME rational odd block family. -/
structure OriginalCliffordInput {H C A : Type} [Group H] [Group C] [Group A]
    {s : ℕ} (zH : Subgroup.center H) (z0 : C) (E : Subgroup C)
    (volume : (Fin (2*s) → ZMod 2) → C)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (cliff : H →* A) (minusOne : Subgroup.center A)
    (lengths : Fin (2*s) → ℕ) (generator : Fin (2*s) → A) : Prop where
  faithful : Function.Injective cliff
  scalar : cliff zH = minusOne
  odd_lengths : ∀ i, Odd (lengths i)
  squares : ∀ i, generator i ^ 2 = (minusOne : A) ^ ((lengths i - 1) / 2)
  anticommute : ∀ i j, i ≠ j →
    generator i * generator j = (minusOne : A) * (generator j * generator i)
  even_word : ∀ v, (∑ i, v i) = 0 →
    cliff (volumeH v) = (List.ofFn (fun i => generator i ^ (v i).val)).prod
  normal_form : ∀ e ∈ E, ∃ b : Bool, ∃ v : Fin (2*s) → ZMod 2,
    (∑ i, v i) = 0 ∧ e = z0 ^ b.toNat * volume v

private instance signNormal {A : Type} [Group A] (z : Subgroup.center A) :
    (Subgroup.zpowers (z : A)).Normal := by
  constructor
  intro a ha b
  have hc : a ∈ Subgroup.center A := (Subgroup.zpowers_le.mpr z.property) ha
  have he := Subgroup.mem_center_iff.mp hc b
  simpa only [he, mul_assoc, mul_inv_cancel, mul_one] using ha

private theorem list_square_one {A : Type} [Monoid A] (l : List A)
    (hsquare : ∀ a ∈ l, a ^ 2 = 1)
    (hcommute : ∀ a ∈ l, ∀ b ∈ l, Commute a b) : l.prod ^ 2 = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc : Commute a l.prod := Commute.list_prod_right l a (by
      intro b hb
      exact hcommute a (List.mem_cons_self) b (List.mem_cons_of_mem a hb))
    have hl := ih
      (fun b hb => hsquare b (List.mem_cons_of_mem a hb))
      (fun b hb c hc => hcommute b (List.mem_cons_of_mem a hb)
        c (List.mem_cons_of_mem a hc))
    rw [List.prod_cons, hc.mul_pow, hsquare a List.mem_cons_self, hl, one_mul]

private theorem even_volume_four {H C A : Type} [Group H] [Group C] [Group A]
    {s : ℕ} (zH : Subgroup.center H) (hzH : zH * zH = 1)
    (z0 : C) (E : Subgroup C)
    (volume : (Fin (2*s) → ZMod 2) → C)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (cliff : H →* A) (minusOne : Subgroup.center A)
    (lengths : Fin (2*s) → ℕ) (generator : Fin (2*s) → A)
    (h : OriginalCliffordInput zH z0 E volume volumeH cliff minusOne lengths generator)
    (v : Fin (2*s) → ZMod 2) (hv : (∑ i, v i) = 0) : volumeH v ^ 4 = 1 := by
  let Z := Subgroup.zpowers (minusOne : A)
  let q : A →* A ⧸ Z := QuotientGroup.mk' Z
  have hz : (minusOne : A) ^ 2 = 1 := by
    rw [← h.scalar, ← map_pow]
    have hh : (zH : H) ^ 2 = 1 := by
      exact congrArg Subtype.val (show zH ^ 2 = 1 by simpa only [pow_two] using hzH)
    rw [hh, map_one]
  have hqz : q (minusOne : A) = 1 :=
    (QuotientGroup.eq_one_iff (minusOne : A)).mpr (Subgroup.mem_zpowers _)
  have hqsquare (i : Fin (2*s)) : q (generator i) ^ 2 = 1 := by
    rw [← map_pow, h.squares, map_pow, hqz, one_pow]
  have hqcommute (i j : Fin (2*s)) : Commute (q (generator i)) (q (generator j)) := by
    by_cases he : i = j
    · subst j; exact Commute.refl _
    · change q (generator i) * q (generator j) = q (generator j) * q (generator i)
      rw [← map_mul, h.anticommute i j he, map_mul, hqz, one_mul, map_mul]
  let l := List.ofFn (fun i : Fin (2*s) => q (generator i) ^ (v i).val)
  have hl : l.prod ^ 2 = 1 := list_square_one l (by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      rw [← pow_mul, Nat.mul_comm (v i).val 2, pow_mul, hqsquare, one_pow]) (by
      intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact (hqcommute i j).pow_pow _ _)
  have hqword : q (cliff (volumeH v)) ^ 2 = 1 := by
    rw [h.even_word v hv, map_list_prod]
    rw [List.map_ofFn]
    have he : ((q : A → A ⧸ Z) ∘ fun i : Fin (2*s) => generator i ^ (v i).val) =
        (fun i : Fin (2*s) => q (generator i) ^ (v i).val) := by
      funext i
      exact map_pow q (generator i) (v i).val
    rw [he]
    exact hl
  have hmem : cliff (volumeH v) ^ 2 ∈ Z := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (cliff (volumeH v) ^ 2) = 1
    rw [map_pow]
    exact hqword
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hsign : ((minusOne : A) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast, hz, one_zpow]
  apply h.faithful
  rw [map_pow, map_one]
  calc
    cliff (volumeH v) ^ 4 = (cliff (volumeH v) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [← hk]; exact hsign

section OriginalFiniteSubgroup
variable {G C H T A Pair : Type} [Group G] [Group C] [Group H] [CommGroup T]
  [Group A] {s : ℕ}
  (N : Subgroup G) (B : Pair → Subgroup N) (p0 : Pair)
  (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C)))
  (z0 : C) (E : Subgroup C) (volume : (Fin (2*s) → ZMod 2) → C)
  (jH : Subgroup.center H →* T) (zH : Subgroup.center H) (hzH : zH * zH = 1)
  (iC : C →* (H × T) ⧸ diagonalKernel jH)
  (hcentre : iC z0 = OddDOriginalBoundaryCoordinatesR57.spin jH (zH : H))
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (hvolume : ∀ v, (∑ i, v i) = 0 →
    iC (volume v) = OddDOriginalBoundaryCoordinatesR57.spin jH (volumeH v))
  (cliff : H →* A) (minusOne : Subgroup.center A)
  (lengths : Fin (2*s) → ℕ) (generator : Fin (2*s) → A)
  (hClifford : OriginalCliffordInput zH z0 E volume volumeH cliff minusOne lengths generator)
  (hB0 : B0 = E.comap (F.eqLocus (MonoidHom.id C)).subtype)
  (himage : B0.map phi = (B p0).map N.subtype)
  (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel jH, (FH.prodMap FT) z = z)
  (model : G ≃* targetFixed (diagonalKernel jH) (FH.prodMap FT) hf)
  (hmodel : ∀ c : F.eqLocus (MonoidHom.id C), (model (phi c)).val = iC c)
  [MulAction G Pair] (eB : ∀ g : G, ∀ p : Pair, B p ≃* B (g • p))
  (hbaseOrbit : ∀ p : Pair, ∃ g : G, g • p0 = p)

include hzH hcentre hvolume hClifford hB0 himage hmodel eB hbaseOrbit in
/-- Primitive Clifford words and the literal regular-image square give exponent
four on the GIVEN finite B family. No global injectivity of iC is used. -/
theorem original_B_four : ∀ p : Pair, ∀ b : B p, b ^ 4 = 1 := by
  have hregular (e : C) (he : e ∈ E) : iC e ^ 4 = 1 := by
    obtain ⟨sign, v, hv, rfl⟩ := hClifford.normal_form e he
    let spin := OddDOriginalBoundaryCoordinatesR57.spin jH
    have hzfour : (zH : H) ^ 4 = 1 := by
      have hz2 : (zH : H) ^ 2 = 1 := congrArg Subtype.val (show zH ^ 2 = 1 by simpa only [pow_two] using hzH)
      calc
        (zH : H) ^ 4 = ((zH : H) ^ 2) ^ 2 := by rw [← pow_mul]
        _ = 1 := by rw [hz2, one_pow]
    have hc : Commute (spin (zH : H)) (spin (volumeH v)) := by
      change spin (zH : H) * spin (volumeH v) = spin (volumeH v) * spin (zH : H)
      rw [← map_mul, ← map_mul]
      exact congrArg spin (Subgroup.mem_center_iff.mp zH.property (volumeH v)).symm
    rw [map_mul, map_pow, hcentre, hvolume v hv, (hc.pow_left _).mul_pow]
    have hfirst : (spin (zH : H) ^ sign.toNat) ^ 4 = 1 := by
      rw [← pow_mul, Nat.mul_comm sign.toNat 4, pow_mul, ← map_pow, hzfour, map_one, one_pow]
    rw [hfirst, one_mul, ← map_pow,
      even_volume_four zH hzH z0 E volume volumeH cliff minusOne lengths generator hClifford v hv,
      map_one]
  have hbase (b : B p0) : b ^ 4 = 1 := by
    have hb : ((b : N) : G) ∈ B0.map phi := by
      rw [himage]
      exact ⟨(b : N), b.property, rfl⟩
    obtain ⟨c, hc, he⟩ := hb
    have hcE : (c : C) ∈ E := by
      exact (congrArg (fun V : Subgroup (F.eqLocus (MonoidHom.id C)) => c ∈ V) hB0).mp hc
    have hcmodel : model (phi c) ^ 4 = 1 := by
      apply Subtype.ext
      change (model (phi c)).val ^ 4 = 1
      rw [hmodel]
      exact hregular c hcE
    have hcpow : phi c ^ 4 = 1 := model.injective (by
      rw [map_pow, map_one]
      exact hcmodel)
    apply Subtype.ext
    apply Subtype.ext
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, he] using hcpow
  intro p
  obtain ⟨g, rfl⟩ := hbaseOrbit p
  intro b
  obtain ⟨a, rfl⟩ := (eB g p0).surjective b
  rw [← map_pow, hbase a, map_one]
end OriginalFiniteSubgroup

section OriginalCentre
variable {H T G : Type} [Group H] [CommGroup T] [Group G]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)
  (N : Subgroup G) (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
  (hN : N = (spinImage j FH FT hf).comap model.toMonoidHom)
  (hj : Function.Injective j) (hfixed : OriginalFixedCentreInput FH)
  (z omega : Subgroup.center H)
  (hz : z ≠ 1) (hzz : z * z = 1) (hw : omega ≠ 1) (hwz : omega ≠ z)
  (hwords : Function.Surjective (centreWord z omega))

include model hN hj hfixed hz hzz hw hwz hwords in
/-- The actual fixed-centre inclusion and regular-embedding equivalence transfer
the algebraic four-word calculation to the SAME finite centre of N. -/
theorem original_centre_four : ∀ c : Subgroup.center N, c ^ 4 = 1 := by
  let e := spinEquivN j FH FT hf N model hN hj
  intro c
  let a := centerMapOfSurjective e.symm.toMonoidHom e.symm.surjective c
  let b : Subgroup.center H := ⟨((a : fixedSpin FH) : H), hfixed a a.property⟩
  have hb : b ^ 4 = 1 := by
    rw [← centre_card_four z omega hz hzz hw hwz hwords]
    exact pow_card_eq_one'
  have ha : (a : fixedSpin FH) ^ 4 = 1 := by
    apply Subtype.ext
    change ((a : fixedSpin FH) : H) ^ 4 = 1
    exact congrArg (fun t : Subgroup.center H => (t : H)) hb
  change (e.symm (c : N)) ^ 4 = 1 at ha
  apply Subtype.ext
  apply e.symm.injective
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one] using ha

include model hN hj hfixed hz hzz hw hwz hwords in
/-- Values of the SAME central character lie in CF4; this is a value-field claim. -/
theorem original_central_values (chi : Irr N) :
    ∀ c : Subgroup.center N,
      (chi.realization.centralCharacter c : ℂ) ∈ cyclotomicField 4 := by
  intro c
  apply mem_cyclotomicField_of_pow_eq_one
  change (((Units.coeHom ℂ).comp chi.realization.centralCharacter) c) ^ 4 = 1
  rw [← map_pow, original_centre_four j FH FT hf N model hN hj hfixed
    z omega hz hzz hw hwz hwords c, map_one]
end OriginalCentre
end Feit.OddDOriginalCliffordExponentR58
