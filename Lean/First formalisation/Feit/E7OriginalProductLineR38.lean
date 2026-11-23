import Feit.MatrixCarrierEmbeddingTransfer
import Feit.CyclicCarrierValueField

/-! The literal odd-E7 central product and its line, using the retained
matrix embedding and product-field constructions. No faithful character
or desired carrier/line is an input. -/

noncomputable section
namespace Feit.E7OriginalProductLineR38
open Matrix

variable {F L N : Type*} [Field F] [Field L] [Algebra F L] [Group N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

private def pairMap : Lˣ × Multiplicative F →* N :=
  iota.comp (FiniteFieldMatrixCarrier.embedding basis)

private theorem pairMap_injective
    (hker : iota.ker = MatrixSignQuotient.signs F) :
    Function.Injective (pairMap iota basis) := by
  intro x y h
  have he := MatrixCarrierEmbeddingTransfer.carrier_injective iota hker h
  have hsnd := congrArg Prod.snd he
  exact Prod.ext
    (FiniteFieldMatrixCarrier.regular_injective basis (congrArg Prod.fst he)) hsnd

private theorem pairMap_center
    (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
    (x : Lˣ × Multiplicative F) :
    pairMap iota basis x ∈ Subgroup.center N ↔ x = 1 := by
  constructor
  · intro hx
    have he := (MatrixCarrierEmbeddingTransfer.carrier_mem_center_iff iota hker h2
      (FiniteFieldMatrixCarrier.regular basis x.1, x.2)).mp hx
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    apply Prod.ext
    · apply FiniteFieldMatrixCarrier.regular_injective basis
      change FiniteFieldMatrixCarrier.regular basis x.1 =
        FiniteFieldMatrixCarrier.regular basis (1 : Lˣ)
      simpa only [map_one, Prod.fst_one] using hfst
    · exact hsnd
  · rintro rfl
    simp [pairMap]

abbrev Factors (c : Lˣ) :=
  Subgroup.zpowers c × Subgroup.zpowers (Multiplicative.ofAdd (1 : F))

private def factorsMap (c : Lˣ) : Factors (F := F) c →* N :=
  (pairMap iota basis).comp
    ((Subgroup.zpowers c).subtype.prodMap
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : F))).subtype)

private theorem factorsMap_injective
    (hker : iota.ker = MatrixSignQuotient.signs F) (c : Lˣ) :
    Function.Injective (factorsMap iota basis c) := by
  intro x y h
  have he := pairMap_injective iota basis hker h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Subtype.ext (congrArg Prod.snd he))

private theorem factorsMap_center
    (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
    (c : Lˣ) (x : Factors (F := F) c) :
    factorsMap iota basis c x ∈ Subgroup.center N ↔ x = 1 := by
  constructor
  · intro hx
    have he := (pairMap_center iota basis hker h2 _).mp hx
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he))
  · rintro rfl
    simp

def centralProduct (c : Lˣ) :
    Subgroup.center N × Factors (F := F) c →* N where
  toFun x := (x.1 : N) * factorsMap iota basis c x.2
  map_one' := by simp
  map_mul' x y := by
    change ((x.1 : N) * (y.1 : N)) * factorsMap iota basis c (x.2 * y.2) =
      ((x.1 : N) * factorsMap iota basis c x.2) *
        ((y.1 : N) * factorsMap iota basis c y.2)
    rw [map_mul]
    have hcomm : Commute (y.1 : N) (factorsMap iota basis c x.2) :=
      (Subgroup.mem_center_iff.mp y.1.property (factorsMap iota basis c x.2)).symm
    exact hcomm.mul_mul_mul_comm _ _

theorem centralProduct_injective
    (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
    (c : Lˣ) : Function.Injective (centralProduct iota basis c) := by
  apply (injective_iff_map_eq_one (centralProduct iota basis c)).mpr
  intro x hx
  change (x.1 : N) * factorsMap iota basis c x.2 = 1 at hx
  have he : factorsMap iota basis c x.2 = (x.1 : N)⁻¹ := by
    calc
      _ = (x.1 : N)⁻¹ * ((x.1 : N) * factorsMap iota basis c x.2) :=
        (inv_mul_cancel_left _ _).symm
      _ = _ := by rw [hx, mul_one]
  have hx2 : x.2 = 1 := (factorsMap_center iota basis hker h2 c x.2).mp
    (by rw [he]; exact (Subgroup.center N).inv_mem x.1.property)
  have hx1 : x.1 = 1 := by
    apply Subtype.ext
    change (x.1 : N) = 1
    simpa only [hx2, map_one, mul_one] using hx
  exact Prod.ext hx1 hx2

theorem centralProduct_proper (c : Lˣ)
    (hnoncomm : ¬ IsMulCommutative N) :
    (centralProduct iota basis c).range < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (MonoidHom.range_eq_top.mp he) x
  obtain ⟨b, rfl⟩ := (MonoidHom.range_eq_top.mp he) y
  rw [← map_mul, ← map_mul, mul_comm' a b]

def torusGenerator (c : Lˣ) : Subgroup.zpowers c :=
  ⟨c, Subgroup.mem_zpowers c⟩

def unipotentGenerator : Subgroup.zpowers (Multiplicative.ofAdd (1 : F)) :=
  ⟨Multiplicative.ofAdd 1, Subgroup.mem_zpowers _⟩

theorem subgroup_generator {G : Type*} [Group G] (g : G)
    (x : Subgroup.zpowers g) : x ∈ Subgroup.zpowers (⟨g, Subgroup.mem_zpowers g⟩ :
      Subgroup.zpowers g) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩

/-- The original central scalar and the two literal matrix factors give a
proper subgroup and its line. In particular no faithful-rho premise occurs. -/
theorem original_product_line
    (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
    (hnoncomm : ¬ IsMulCommutative N)
    (epsilon : Subgroup.center N →* ℂˣ)
    (hepsilon : ∀ z, (epsilon z : ℂ) = 1 ∨ (epsilon z : ℂ) = -1)
    (c : Lˣ) (B p : ℕ) [CharP F p] (hc : orderOf c = B)
    (hB : 0 < B) (hp : 0 < p) (hcoprime : B.Coprime p)
    (zetaB zetap : ℂˣ) (hzetaB : IsPrimitiveRoot (zetaB : ℂ) B)
    (hzetap : IsPrimitiveRoot (zetap : ℂ) p) :
    ∃ e : (Subgroup.center N × Factors (F := F) c) ≃*
        (centralProduct iota basis c).range,
      (∀ x, (e x : N) = centralProduct iota basis c x) ∧
      (centralProduct iota basis c).range < ⊤ ∧
      ∃ beta : (centralProduct iota basis c).range →* ℂˣ,
        (∀ z, beta (e (z, 1)) = epsilon z) ∧
        beta (e (1, torusGenerator c, 1)) = zetaB ∧
        beta (e (1, 1, unipotentGenerator (F := F))) = zetap ∧
        characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p) := by
  have hcg : orderOf (torusGenerator c) = B :=
    (orderOf_injective (Subgroup.zpowers c).subtype Subtype.val_injective _).symm.trans hc
  have hug : orderOf (unipotentGenerator (F := F)) = p := by
    rw [← orderOf_injective
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : F))).subtype Subtype.val_injective]
    exact CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p)
  obtain ⟨beta0, hz, hd, hu, hfield⟩ := CyclicCarrierValueField.exists_product_line
    epsilon hepsilon (torusGenerator c) (subgroup_generator c)
    (unipotentGenerator (F := F)) (subgroup_generator (Multiplicative.ofAdd (1 : F)))
    hB hp hcoprime zetaB zetap hzetaB hzetap hcg hug
  let e := MonoidHom.ofInjective (centralProduct_injective iota basis hker h2 c)
  refine ⟨e, (fun _ => rfl), centralProduct_proper iota basis c hnoncomm,
    CyclicCarrierValueField.transport e beta0, ?_, ?_, ?_, ?_⟩
  · intro z
    simpa only [CyclicCarrierValueField.transport_apply] using hz z
  · simpa only [CyclicCarrierValueField.transport_apply] using hd
  · simpa only [CyclicCarrierValueField.transport_apply] using hu
  · exact (CyclicCarrierValueField.transport_field e beta0).trans hfield

private theorem factorsMap_powers (c : Lˣ) (r s : ℤ) :
    factorsMap iota basis c
      (torusGenerator c ^ r, unipotentGenerator (F := F) ^ s) =
      iota (FiniteFieldMatrixCarrier.torus basis c) ^ r *
        iota (FiniteFieldMatrixCarrier.unipotent basis) ^ s := by
  change pairMap iota basis (c ^ r, Multiplicative.ofAdd (1 : F) ^ s) = _
  have he : (c ^ r, Multiplicative.ofAdd (1 : F) ^ s) =
      (c, (1 : Multiplicative F)) ^ r * (1, Multiplicative.ofAdd (1 : F)) ^ s := by
    ext <;> simp
  rw [he, map_mul, map_zpow, map_zpow]
  rfl

theorem centralProduct_powers (c : Lˣ) (z : Subgroup.center N) (r s : ℤ) :
    centralProduct iota basis c
      (z, torusGenerator c ^ r, unipotentGenerator (F := F) ^ s) =
      (z : N) * (iota (FiniteFieldMatrixCarrier.torus basis c) ^ r *
        iota (FiniteFieldMatrixCarrier.unipotent basis) ^ s) := by
  change (z : N) * factorsMap iota basis c _ = _
  rw [factorsMap_powers]

end Feit.E7OriginalProductLineR38
