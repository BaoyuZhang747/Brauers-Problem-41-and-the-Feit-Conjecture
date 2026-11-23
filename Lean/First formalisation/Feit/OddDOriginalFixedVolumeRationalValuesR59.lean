import Feit.OddDOriginalFixedVolumeProjectorR59

/-! Square and value calculation for the SAME original fixed even-volume group.

The individual generator squares refer to the actual normalized odd rational
blocks, as in OriginalCliffordInput. They are not consequences of the Frobenius
and anticommutation fields alone. The aggregate square is proved here.
Only the y=0 scalar-trivial line will be used in the original application;
there is no negative charge, fixed omega or Case-C fixed-centre premise.
The original geometric dictionary and source151 limits remain unchanged. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalFixedVolumeRationalValuesR59
open OddDOriginalVolumeRelationsR59 OddDOriginalFixedVolumeCentreR59
open OddDOriginalFixedVolumeProjectorR59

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

variable {H A : Type} [Group H] [Group A] {s : ℕ}
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (h : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
  (EH : Subgroup H) (hS : OriginalSignedInput zH EH volumeH)
  (lengths : Fin (2*s) → ℕ)
  (hSquare : ∀ i, generator i ^ 2 = (minusOne : A) ^ ((lengths i - 1) / 2))

include h hSquare in
private theorem even_square_mem_scalar (v : Fin (2*s) → ZMod 2)
    (hv : (∑ i, v i) = 0) : volumeH v ^ 2 ∈ Subgroup.zpowers (zH : H) := by
  let Z := Subgroup.zpowers (minusOne : A)
  let q : A →* A ⧸ Z := QuotientGroup.mk' Z
  have hqz : q (minusOne : A) = 1 :=
    (QuotientGroup.eq_one_iff (minusOne : A)).mpr (Subgroup.mem_zpowers _)
  have hqsquare (i : Fin (2*s)) : q (generator i) ^ 2 = 1 := by
    rw [← map_pow, hSquare, map_pow, hqz, one_pow]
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
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨n, ?_⟩
  apply h.faithful
  simpa only [map_zpow, map_pow, h.scalar] using hn

include h hS hSquare in
/-- Every element of the actual fixed even-volume group squares into its
existing scalar subgroup. No square-in-scalar outcome is supplied. -/
theorem fixed_square_mem_scalar (e : originalFixed EH FH) :
    e ^ 2 ∈ scalarSubgroup zH minusOne volumeH cliff generator FH FA delta h EH hS := by
  obtain ⟨b, v, hv, he⟩ := hS.exhaustive e.val.val e.property
  have hvol : volumeH v ^ 2 ∈ Subgroup.zpowers (zH : H) :=
    even_square_mem_scalar zH minusOne volumeH cliff generator FH FA delta h lengths hSquare v hv
  have hc : Commute (zH : H) (volumeH v) :=
    (Subgroup.mem_center_iff.mp zH.property (volumeH v)).symm
  have hmem : e.val.val ^ 2 ∈ Subgroup.zpowers (zH : H) := by
    rw [he, (hc.pow_left b.toNat).mul_pow]
    exact (Subgroup.zpowers (zH : H)).mul_mem
      ((Subgroup.zpowers (zH : H)).pow_mem
        ((Subgroup.zpowers (zH : H)).pow_mem (Subgroup.mem_zpowers _) b.toNat) 2) hvol
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  change e ^ 2 ∈ Subgroup.zpowers
    (scalarElement zH minusOne volumeH cliff generator FH FA delta h EH hS)
  refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change (zH : H) ^ n = e.val.val ^ 2
  exact hn

include h hS hSquare in
/-- Values of the SAME scalar-trivial degree-one character on the actual
fixed even-volume subgroup are signs. Its determinant character is constructed
from beta's own realization, never supplied as an independent replacement. -/
theorem linear_values {K : Type} [Group K]
    (beta : Irr K) (i : originalFixed EH FH →* K) (hdegree : beta.degree = 1)
    (htrivial : beta (i (scalarElement zH minusOne volumeH cliff generator FH FA delta h EH hS)) = 1)
    (e : originalFixed EH FH) : beta (i e) = 1 ∨ beta (i e) = -1 := by
  let f : originalFixed EH FH →* ℂˣ := beta.realization.determinantCharacter.comp i
  have hf (x : originalFixed EH FH) : (f x : ℂ) = beta (i x) := by
    change (beta.realization.determinantCharacter (i x) : ℂ) = beta (i x)
    exact (beta.realization.character_eq_determinant_of_degree_one hdegree (i x)).symm.trans
      (congrFun beta.realization_character (i x))
  let z := scalarElement zH minusOne volumeH cliff generator FH FA delta h EH hS
  have hz : f z = 1 := by
    apply Units.ext
    exact (hf z).trans htrivial
  have he := fixed_square_mem_scalar zH minusOne volumeH cliff generator FH FA delta h EH hS
    lengths hSquare e
  change e ^ 2 ∈ Subgroup.zpowers z at he
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp he
  have hs : f e ^ 2 = 1 := by
    rw [← map_pow, ← hn, map_zpow, hz, one_zpow]
  have hsq := congrArg (fun u : ℂˣ => (u : ℂ)) hs
  change (f e : ℂ) ^ 2 = 1 at hsq
  rw [hf e] at hsq
  exact sq_eq_one_iff.mp hsq

include h hS hSquare in
/-- Rational values on the SAME finite factor. This does not assert a field
bound on the rest of the original lower group or on its central anchor. -/
theorem linear_values_rational {K : Type} [Group K]
    (beta : Irr K) (i : originalFixed EH FH →* K) (hdegree : beta.degree = 1)
    (htrivial : beta (i (scalarElement zH minusOne volumeH cliff generator FH FA delta h EH hS)) = 1)
    (e : originalFixed EH FH) : ∃ q : ℚ, (q : ℂ) = beta (i e) := by
  rcases linear_values zH minusOne volumeH cliff generator FH FA delta h EH hS lengths hSquare
    beta i hdegree htrivial e with hp | hn
  · exact ⟨1, by simpa using hp.symm⟩
  · exact ⟨-1, by simpa using hn.symm⟩

end Feit.OddDOriginalFixedVolumeRationalValuesR59
