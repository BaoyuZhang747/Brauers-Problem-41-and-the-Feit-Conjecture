import Feit.OddDOriginalRepeatedTaylorProjectorR67
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! SOURCE-ONLY draft of the repeated-parts component application.

The prospective LS2012 input is the actual tensor reduction of the SAME
orthogonal centralizer, with its connected unipotent kernel. It is not an
input pc, component order, Taylor total or fixedness conclusion. The actual
geometric comparison with identity components and with the regular group
is kept separate below. In particular the literal quotient defined here
is not silently identified with the regular component group.

The matrices are on multiplicity spaces of dimensions one and two. The
tensor determinant and scalar -I calculation are original deductions.
The I=Fin(2*s)+Fin(t-s) indices are not the all-2*t Clifford indices.
No general centralizer theorem, Cayley theorem or component count is reproved.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators Kronecker
namespace Feit.OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedTaylorProjectorR67

def multiplicity {s t : ℕ} : SignIndex s t → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

def scalarSign {K : Type*} [Ring K] (v : ZMod 2) : K := if v = 0 then 1 else -1

private theorem scalarSign_add {K : Type*} [Ring K] (v w : ZMod 2) :
    scalarSign (K := K) (v+w) = scalarSign v * scalarSign w := by
  have hv : v = 0 ∨ v = 1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hw : w = 0 ∨ w = 1 := by
    fin_cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hz : scalarSign (K := K) 0 = 1 := if_pos rfl
  have ho : scalarSign (K := K) 1 = -1 := if_neg (by decide : (1 : ZMod 2) ≠ 0)
  have htwo : (1 + 1 : ZMod 2) = 0 := rfl
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · rw [zero_add, hz, one_mul]
  · rw [zero_add, hz, one_mul]
  · rw [add_zero, hz, mul_one]
  · rw [htwo, hz, ho, neg_mul_neg, one_mul]

def signCharacter (K : Type*) [Ring K] : Multiplicative (ZMod 2) →* K where
  toFun v := scalarSign (Multiplicative.toAdd v)
  map_one' := by simp [scalarSign]
  map_mul' v w := scalarSign_add _ _

private theorem scalarSign_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (scalarSign (K := K)) := by
  have hn : (-1 : K) ≠ 1 := by
    intro h
    have he := congrArg (fun a : K => a+1) h
    apply h2
    simpa only [neg_add_cancel, one_add_one_eq_two] using he.symm
  intro v w he
  have hv : v = 0 ∨ v = 1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hw : w = 0 ∨ w = 1 := by
    fin_cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hz : scalarSign (K := K) 0 = 1 := if_pos rfl
  have ho : scalarSign (K := K) 1 = -1 := if_neg (by decide : (1 : ZMod 2) ≠ 0)
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · rfl
  · exact False.elim (hn (by simpa only [hz, ho] using he.symm))
  · exact False.elim (hn (by simpa only [hz, ho] using he))
  · rfl

private theorem scalarSign_sum {K : Type*} [CommRing K] {I : Type*} [Fintype I]
    (v : I → ZMod 2) : scalarSign (K := K) (∑ i, v i) = ∏ i, scalarSign (v i) := by
  classical
  have h (a : Finset I) : scalarSign (K := K) (∑ i ∈ a, v i) = ∏ i ∈ a, scalarSign (v i) := by
    induction a using Finset.induction_on with
    | empty => simp [scalarSign]
    | @insert i a hi ih => simp [hi, scalarSign_add, ih]
  simpa using h Finset.univ

/-- The determinant of the literal identity tensor multiplicity matrix. -/
theorem tensor_determinant {K : Type*} [Field K] (d m : ℕ)
    (M : Matrix (Fin m) (Fin m) K) (v : ZMod 2)
    (hd : Odd d) (hdet : M.det = scalarSign v) :
    ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ M).det = scalarSign v := by
  rw [Matrix.det_kronecker]
  simp only [Matrix.det_one, one_pow, one_mul, Fintype.card_fin, hdet]
  by_cases hv : v = 0 <;> simp [scalarSign, hv, hd.neg_one_pow]

/-- The multiplicity matrices of the actual scalar -I give the literal w.
There is no scalar-sign premise: the signs follow from Matrix.det_neg. -/
theorem scalar_minus_identity_signs {s t : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (v : SignIndex s t → ZMod 2)
    (M : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
    (hdet : ∀ i, (M i).det = scalarSign (v i))
    (hscalar : ∀ i, M i = -1) :
    v = (centralSign s t).val := by
  funext i
  apply scalarSign_injective h2
  rw [← hdet i, hscalar i, Matrix.det_neg, Matrix.det_one]
  cases i <;> norm_num [multiplicity, centralSign, scalarSign, Fintype.card_fin]

section TensorReduction
variable {s t : ℕ} {K : Type*} [Field K]
variable (R : SignIndex s t → Type*) [∀ i, Group (R i)]
variable (matrix : ∀ i, R i →* (Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)ˣ)
variable (bits : ∀ i, R i →* Multiplicative (ZMod 2))

/-- Precise per-factor orthogonal determinant dictionary. The sign map must
be the determinant of the SAME natural multiplicity representation. This
universal O(m) dictionary is distinct from LS's centralizer factorization. -/
structure OrthogonalDeterminantDictionary : Prop where
  determinant : ∀ i r, (matrix i r).val.det = scalarSign (Multiplicative.toAdd (bits i r))
  onto : ∀ i, Function.Surjective (bits i)

def factorSigns : (∀ i, R i) →* Multiplicative (SignIndex s t → ZMod 2) where
  toFun r := Multiplicative.ofAdd (fun i => Multiplicative.toAdd (bits i (r i)))
  map_one' := by ext i; simp
  map_mul' r r' := by ext i; simp

/-- The determinant computed from the actual tensor summands; the separate
geometric input must bind these SAME summands to the original centralizer. -/
def tensorProductDeterminant (lengths : SignIndex s t → ℕ) (r : ∀ i, R i) : K :=
  ∏ i, ((1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ (matrix i (r i)).val).det

theorem tensor_product_determinant (D : OrthogonalDeterminantDictionary R matrix bits)
    (lengths : SignIndex s t → ℕ) (hodd : ∀ i, Odd (lengths i)) (r : ∀ i, R i) :
    tensorProductDeterminant R matrix lengths r =
      scalarSign (∑ i, Multiplicative.toAdd (bits i (r i))) := by
  rw [tensorProductDeterminant, scalarSign_sum]
  apply Finset.prod_congr rfl
  intro i hi
  exact tensor_determinant _ _ _ _ (hodd i) (D.determinant i (r i))

variable {C : Type*} [Group C] (reduce : C →* (∀ i, R i))

/-- Algebraic-point part of the prospective general LS input. Onto here is
onto the embedded tensor multiplicity factor, not the original finite sign
quotient. Q is the actual connected unipotent radical. Its geometric
connectedness and all original X/u/partition/map bindings are retained in
the independent SAME geometric comparison, not inferred from this group record. -/
structure PublishedTensorReduction (Q : Subgroup C) : Prop where
  onto : Function.Surjective reduce
  kernel : reduce.ker = Q

def determinantSigns : C →* Multiplicative (SignIndex s t → ZMod 2) :=
  (factorSigns R bits).comp reduce

def totalSign : C →* Multiplicative (ZMod 2) :=
  (signSum s t).toMultiplicative.comp (determinantSigns R bits reduce)

/-- Literal determinant-one condition on the actual tensor reduction. -/
def special : Subgroup C := (totalSign R bits reduce).ker

theorem special_iff_determinant_one (D : OrthogonalDeterminantDictionary R matrix bits)
    (h2 : (2 : K) ≠ 0) (lengths : SignIndex s t → ℕ)
    (hodd : ∀ i, Odd (lengths i)) (c : C) :
    c ∈ special R bits reduce ↔ tensorProductDeterminant R matrix lengths (reduce c) = 1 := by
  rw [tensor_product_determinant R matrix bits D lengths hodd]
  change (∑ i, Multiplicative.toAdd (bits i (reduce c i))) = 0 ↔ _
  constructor
  · intro h; simp [h, scalarSign]
  · intro h
    apply scalarSign_injective h2
    simpa [scalarSign] using h

def specialSigns : special R bits reduce →* Multiplicative (evenSigns s t) where
  toFun c := Multiplicative.ofAdd ⟨Multiplicative.toAdd (determinantSigns R bits reduce c), c.property⟩
  map_one' := by apply congrArg Multiplicative.ofAdd; apply Subtype.ext; ext i; simp [determinantSigns, factorSigns]
  map_mul' c d := by apply congrArg Multiplicative.ofAdd; apply Subtype.ext; ext i; simp [determinantSigns, factorSigns]

theorem specialSigns_surjective (D : OrthogonalDeterminantDictionary R matrix bits)
    (Q : Subgroup C) (L : PublishedTensorReduction R reduce Q) :
    Function.Surjective (specialSigns R bits reduce) := by
  intro v
  have hv (i : SignIndex s t) := D.onto i (Multiplicative.ofAdd ((Multiplicative.toAdd v).val i))
  choose r hr using hv
  obtain ⟨c, hc⟩ := L.onto r
  have hb : Multiplicative.toAdd (determinantSigns R bits reduce c) =
      (Multiplicative.toAdd v).val := by
    funext i
    change Multiplicative.toAdd (bits i (reduce c i)) = _
    simp only [hc, hr, toAdd_ofAdd]
  have hm : c ∈ special R bits reduce := by
    change signSum s t (Multiplicative.toAdd (determinantSigns R bits reduce c)) = 0
    rw [hb]
    exact (Multiplicative.toAdd v).property
  refine ⟨⟨c, hm⟩, ?_⟩
  apply congrArg Multiplicative.ofAdd
  exact Subtype.ext hb

/-- The actual scalar supplied as matrices, with its sign derived rather
than assumed. Centrality/order-two are handled in the subsequent quotient. -/
theorem special_scalar_sign (D : OrthogonalDeterminantDictionary R matrix bits)
    (h2 : (2 : K) ≠ 0) (z : special R bits reduce)
    (hscalar : ∀ i, (matrix i (reduce z i)).val = -1) :
    specialSigns R bits reduce z = Multiplicative.ofAdd (centralSign s t) := by
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact scalar_minus_identity_signs h2 _ _
    (fun i => D.determinant i (reduce z i)) hscalar

/-- The actual field covariance of the multiplicity matrices implies the
determinant-sign covariance. Fixedness of the signs is not a raw premise. -/
theorem determinantSigns_field (D : OrthogonalDeterminantDictionary R matrix bits)
    (h2 : (2 : K) ≠ 0) (F : C →* C) (sigma : K →+* K)
    (hfield : ∀ c i, (matrix i (reduce (F c) i)).val =
      ((matrix i (reduce c i)).val).map sigma) (c : C) :
    determinantSigns R bits reduce (F c) = determinantSigns R bits reduce c := by
  apply congrArg Multiplicative.ofAdd
  funext i
  apply scalarSign_injective h2
  change scalarSign (Multiplicative.toAdd (bits i (reduce (F c) i))) =
    scalarSign (Multiplicative.toAdd (bits i (reduce c i)))
  rw [← D.determinant i (reduce (F c) i), hfield]
  have hmap : (((matrix i (reduce c i)).val).map sigma).det =
      sigma ((matrix i (reduce c i)).val.det) :=
    (sigma.map_det ((matrix i (reduce c i)).val)).symm
  rw [hmap, D.determinant]
  by_cases hi : Multiplicative.toAdd (bits i (reduce c i)) = 0
  · simp only [scalarSign, if_pos hi, map_one]
  · simp only [scalarSign, if_neg hi, map_neg, map_one]

theorem specialSigns_field (D : OrthogonalDeterminantDictionary R matrix bits)
    (h2 : (2 : K) ≠ 0) (F : special R bits reduce →* special R bits reduce)
    (sigma : K →+* K)
    (hfield : ∀ c i, (matrix i (reduce (F c) i)).val =
      ((matrix i (reduce c i)).val).map sigma) (c : special R bits reduce) :
    specialSigns R bits reduce (F c) = specialSigns R bits reduce c := by
  have he := determinantSigns_field R matrix bits
    (reduce.comp (special R bits reduce).subtype) D h2 F sigma hfield c
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact congrArg Multiplicative.toAdd he
end TensorReduction

section Quotient
variable {s t : ℕ} {H : Type*} [Group H]
variable (delta : H →* Multiplicative (evenSigns s t))
variable (z : Subgroup.center H) (hz2 : (z : H) * z = 1)

def scalarKernel : Subgroup H where
  carrier := {x | x = 1 ∨ x = (z : H)}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hz2]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (inv_one)
    · right
      exact inv_eq_of_mul_eq_one_right hz2

instance scalarKernel_normal : (scalarKernel z hz2).Normal := by
  constructor
  rintro a (rfl | rfl) b
  · left; simp
  · right
    have hc := Subgroup.mem_center_iff.mp z.property b
    rw [hc, mul_inv_cancel_right]

instance componentImage_normal :
    (delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2))).Normal :=
  Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

/-- The actual order of quotients: scalar quotient first, image of the
identity component second. Identifying delta.ker with the geometric
identity component is a distinct applicability obligation. -/
abbrev CentralComponentQuotient :=
  (H ⧸ scalarKernel z hz2) ⧸ delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2))

def componentProjection : H →* CentralComponentQuotient delta z hz2 :=
  (QuotientGroup.mk' (delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2)))).comp
    (QuotientGroup.mk' (scalarKernel z hz2))

theorem componentProjection_kernel (hz : delta z = Multiplicative.ofAdd (centralSign s t))
    (x : H) : componentProjection delta z hz2 x = 1 ↔
      delta x = 1 ∨ delta x = Multiplicative.ofAdd (centralSign s t) := by
  constructor
  · intro hx
    have hm : QuotientGroup.mk' (scalarKernel z hz2) x ∈
        delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2)) :=
      (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨y, hy, he⟩ := hm
    have hy0 : delta y = 1 := hy
    have hd := QuotientGroup.eq_iff_div_mem.mp he.symm
    rcases hd with hd | hd
    · left
      have hxy : x = y := div_eq_one.mp hd
      simpa [hxy] using hy0
    · right
      have hxy : x = (z : H) * y := div_eq_iff_eq_mul.mp hd
      rw [hxy, map_mul, hz, hy0, mul_one]
  · rintro (hx | hx)
    · apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨x, hx, rfl⟩
    · apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨(z : H)⁻¹ * x, ?_, ?_⟩
      · change delta ((z : H)⁻¹ * x) = 1
        rw [map_mul, map_inv, hz, hx, inv_mul_cancel]
      · rw [map_mul, map_inv]
        have hq : QuotientGroup.mk' (scalarKernel z hz2) (z : H) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
        rw [hq, inv_one, one_mul]

private theorem delta_kernel_le_projection : delta.ker ≤ (componentProjection delta z hz2).ker := by
  intro x hx
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨x, hx, rfl⟩

/-- Construct the required sign projection through the actual kernel quotient.
No sign projection, desired kernel or cardinality is supplied as a premise. -/
def signProjection (hd : Function.Surjective delta) :
    Multiplicative (evenSigns s t) →* CentralComponentQuotient delta z hz2 :=
  (QuotientGroup.lift delta.ker (componentProjection delta z hz2)
    (delta_kernel_le_projection delta z hz2)).comp
      (QuotientGroup.quotientKerEquivOfSurjective delta hd).symm.toMonoidHom

theorem signProjection_apply_delta (hd : Function.Surjective delta) (x : H) :
    signProjection delta z hz2 hd (delta x) = componentProjection delta z hz2 x := by
  have he : (QuotientGroup.quotientKerEquivOfSurjective delta hd).symm (delta x) =
      QuotientGroup.mk' delta.ker x := by
    apply (QuotientGroup.quotientKerEquivOfSurjective delta hd).injective
    exact (QuotientGroup.quotientKerEquivOfSurjective delta hd).apply_symm_apply (delta x)
  simp only [signProjection, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
    QuotientGroup.mk'_apply, QuotientGroup.lift_mk]

theorem signProjection_surjective (hd : Function.Surjective delta) :
    Function.Surjective (signProjection delta z hz2 hd) := by
  intro a
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective
    (delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2))) a
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (scalarKernel z hz2) b
  refine ⟨delta x, ?_⟩
  rw [signProjection_apply_delta]
  change QuotientGroup.mk' _ (QuotientGroup.mk' _ x) = a
  rw [hx, hb]

theorem signProjection_kernel (hd : Function.Surjective delta)
    (hz : delta z = Multiplicative.ofAdd (centralSign s t)) (v : evenSigns s t) :
    signProjection delta z hz2 hd (Multiplicative.ofAdd v) = 1 ↔
      v = 0 ∨ v = centralSign s t := by
  obtain ⟨x, hx⟩ := hd (Multiplicative.ofAdd v)
  rw [← hx, signProjection_apply_delta, componentProjection_kernel delta z hz2 hz]
  rw [hx]
  rfl

private theorem scalarKernel_frobenius (F : H →* H) (hFz : F z = z) :
    scalarKernel z hz2 ≤ (scalarKernel z hz2).comap F := by
  rintro x (rfl | rfl)
  · exact Or.inl (map_one F)
  · exact Or.inr hFz

def scalarQuotientFrobenius (F : H →* H) (hFz : F z = z) :
    H ⧸ scalarKernel z hz2 →* H ⧸ scalarKernel z hz2 :=
  QuotientGroup.map _ _ F (scalarKernel_frobenius z hz2 F hFz)

private theorem componentImage_frobenius (F : H →* H) (hFz : F z = z)
    (hdelta : ∀ x, delta (F x) = delta x) :
    delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2)) ≤
      (delta.ker.map (QuotientGroup.mk' (scalarKernel z hz2))).comap
        (scalarQuotientFrobenius z hz2 F hFz) := by
  rintro a ⟨x, hx, rfl⟩
  refine ⟨F x, ?_, rfl⟩
  change delta (F x) = 1
  rw [hdelta]
  exact hx

def componentFrobenius (F : H →* H) (hFz : F z = z)
    (hdelta : ∀ x, delta (F x) = delta x) :
    CentralComponentQuotient delta z hz2 →* CentralComponentQuotient delta z hz2 :=
  QuotientGroup.map _ _ (scalarQuotientFrobenius z hz2 F hFz)
    (componentImage_frobenius delta z hz2 F hFz hdelta)

theorem componentFrobenius_projection (F : H →* H) (hFz : F z = z)
    (hdelta : ∀ x, delta (F x) = delta x) (x : H) :
    componentFrobenius delta z hz2 F hFz hdelta
      (componentProjection delta z hz2 x) = componentProjection delta z hz2 (F x) := rfl

/-- The complete R67 input is now a conclusion on the literal central
component quotient. The generic hdelta is to be filled by the preceding
actual matrix-field theorem, not a cited component-fixedness assertion. -/
theorem constructed_component_input (hd : Function.Surjective delta)
    (hz : delta z = Multiplicative.ofAdd (centralSign s t))
    (F : H →* H) (hFz : F z = z) (hdelta : ∀ x, delta (F x) = delta x) :
    OriginalComponentInput (signProjection delta z hz2 hd)
      (componentFrobenius delta z hz2 F hFz hdelta) := by
  refine ⟨signProjection_surjective delta z hz2 hd,
    signProjection_kernel delta z hz2 hd hz, ?_⟩
  intro v
  obtain ⟨x, hx⟩ := hd v
  rw [← hx, signProjection_apply_delta, componentFrobenius_projection]
  rw [← signProjection_apply_delta delta z hz2 hd (F x), hdelta]
  exact signProjection_apply_delta delta z hz2 hd x
end Quotient

section OriginalTensorApplication
variable {s t : ℕ} {K : Type*} [Field K]
variable (R : SignIndex s t → Type*) [∀ i, Group (R i)]
variable (matrix : ∀ i, R i →* (Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)ˣ)
variable (bits : ∀ i, R i →* Multiplicative (ZMod 2))
variable {C : Type*} [Group C] (reduce : C →* (∀ i, R i))
variable (D : OrthogonalDeterminantDictionary R matrix bits)
variable (Q : Subgroup C) (L : PublishedTensorReduction R reduce Q)
variable (z : Subgroup.center (special R bits reduce))
variable (hz2 : (z : special R bits reduce) * z = 1)
variable (F : special R bits reduce →* special R bits reduce)
variable (hFz : F z = z) (sigma : K →+* K) (h2 : (2 : K) ≠ 0)
variable (hfield : ∀ c i, (matrix i (reduce (F c) i)).val =
  ((matrix i (reduce c i)).val).map sigma)

/-- Original matrix-bound application of the quotient argument. The raw
inputs are a tensor reduction, natural orthogonal determinant dictionary,
literal scalar matrices and the actual matrix-field square. No pc, component
order, Taylor total or component fixedness is supplied. Actual X/u/partition
and identity-component/regular-group comparison remain an explicit separate
application boundary; this theorem is not their inhabitant. -/
theorem tensor_component_input
    (hscalar : ∀ i, (matrix i (reduce (z : special R bits reduce) i)).val = -1) :
    OriginalComponentInput
      (signProjection (specialSigns R bits reduce) z hz2
        (specialSigns_surjective R matrix bits reduce D Q L))
      (componentFrobenius (specialSigns R bits reduce) z hz2 F hFz
        (specialSigns_field R matrix bits reduce D h2 F sigma hfield)) := by
  exact constructed_component_input (specialSigns R bits reduce) z hz2
    (specialSigns_surjective R matrix bits reduce D Q L)
    (special_scalar_sign R matrix bits reduce D h2 z hscalar)
    F hFz (specialSigns_field R matrix bits reduce D h2 F sigma hfield)
end OriginalTensorApplication

section RationalTwists
variable {s t : ℕ} {A : Type*} [Group A]
variable (pc : Multiplicative (evenSigns s t) →* A) (F : A →* A)
variable (h : OriginalComponentInput pc F)
include h

private theorem component_commutative (a b : A) : a*b = b*a := by
  obtain ⟨v, rfl⟩ := h.onto a
  obtain ⟨w, rfl⟩ := h.onto b
  rw [← map_mul, mul_comm v w, map_mul]

/-- An all-class statement keeps every actual transport and inner-twist
square. It never infers arbitrary representative fixedness from a basepoint. -/
theorem all_class_twisted_inputs {Class : Type*} {Ac : Class → Type*}
    [∀ c, Group (Ac c)] (transport : ∀ c, A ≃* Ac c)
    (twist : Class → A) (Fc : ∀ c, Ac c →* Ac c)
    (htransport : ∀ c a,
      Fc c (transport c a) = transport c (twist c * F a * (twist c)⁻¹)) :
    ∀ c, OriginalComponentInput ((transport c).toMonoidHom.comp pc) (Fc c) := by
  intro c
  constructor
  · exact (transport c).surjective.comp h.onto
  · intro v
    change transport c (pc (Multiplicative.ofAdd v)) = 1 ↔ _
    rw [← (transport c).map_one, (transport c).injective.eq_iff]
    exact h.kernel v
  · intro v
    change Fc c (transport c (pc v)) = transport c (pc v)
    rw [htransport, h.frobenius]
    have hc := component_commutative pc F h (twist c) (pc v)
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
end RationalTwists
end Feit.OddDOriginalRepeatedComponentModelR67
