import Feit.E7DiagonalPrimeLeviR44
import Feit.E6CyclicSubgroupR38
import Feit.CentralCharacter

/-! The higher-B paired carrier uses the SAME prime-field SL3 x short SL2
root embedding. The central sign is the original character's central
character. The actual carrier, injection, properness, prescribed line and
exact field are derived; no Candidate or matched-pair outcome is supplied.
The original root embedding and identification of the Spin centre remain
explicit structural interpretation data. The separate original swapped
finite-field norm calculation is not a new published source input. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedPrimeProductLineR54
open Matrix CyclicComplexPairingR3
open scoped MatrixGroups

variable {F E N : Type} [Field F] [Field E] [Algebra F E] [Group N]
  (iota : SL(3, F) × SL(2, F) →* N)
  (basis : Module.Basis (Fin 2) F E)

def pairMap : Eˣ × Multiplicative F →* N :=
  iota.comp ((E7DiagonalPrimeLeviR44.normCorrected basis).prodMap
    SL2BruhatCoordinatesR19.upperHom)

theorem pairMap_injective (hiota : Function.Injective iota) :
    Function.Injective (pairMap iota basis) := by
  intro x y h
  have he := hiota h
  apply Prod.ext
  · exact E7DiagonalPrimeLeviR44.normCorrected_injective basis (congrArg Prod.fst he)
  · exact MatrixNormCarrier.unipotent_injective (congrArg Prod.snd he)

theorem pairMap_center (hiota : Function.Injective iota) (hneg : (-1 : F) ≠ 1)
    (hcenter : ∀ z : Subgroup.center N,
      (z : N) = 1 ∨ (z : N) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (x : Eˣ × Multiplicative F) :
    pairMap iota basis x ∈ Subgroup.center N ↔ x = 1 := by
  constructor
  · intro hx
    rcases hcenter ⟨pairMap iota basis x, hx⟩ with h | h
    · apply pairMap_injective iota basis hiota
      simpa only [map_one] using h
    · have he := hiota h
      have hs := congrArg Prod.snd he
      have hdiag := congrArg (fun g : SL(2, F) => (g : Matrix (Fin 2) (Fin 2) F) 0 0) hs
      change (SL2BruhatCoordinatesR19.upperHom x.2 : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (SL2BruhatCoordinatesR19.diagonal ((-1 : Fˣ) : F) (-1 : Fˣ).ne_zero :
          Matrix (Fin 2) (Fin 2) F) 0 0 at hdiag
      have bad : (1 : F) = -1 := by
        simpa [SL2BruhatCoordinatesR19.upperHom_apply,
          SL2BruhatCoordinatesR19.upper_coe,
          SL2BruhatCoordinatesR19.diagonal_coe] using hdiag
      exact (hneg bad.symm).elim
  · rintro rfl
    simp

abbrev Factors (d : Eˣ) :=
  Subgroup.zpowers d × Subgroup.zpowers (Multiplicative.ofAdd (1 : F))

def factorsMap (d : Eˣ) : Factors (F := F) d →* N :=
  (pairMap iota basis).comp
    ((Subgroup.zpowers d).subtype.prodMap
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : F))).subtype)

theorem factorsMap_injective (hiota : Function.Injective iota) (d : Eˣ) :
    Function.Injective (factorsMap iota basis d) := by
  intro x y h
  have he := pairMap_injective iota basis hiota h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Subtype.ext (congrArg Prod.snd he))

theorem factorsMap_center (hiota : Function.Injective iota) (hneg : (-1 : F) ≠ 1)
    (hcenter : ∀ z : Subgroup.center N,
      (z : N) = 1 ∨ (z : N) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (d : Eˣ) (x : Factors (F := F) d) :
    factorsMap iota basis d x ∈ Subgroup.center N ↔ x = 1 := by
  constructor
  · intro hx
    have he := (pairMap_center iota basis hiota hneg hcenter _).mp hx
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he))
  · rintro rfl
    simp

def centralProduct (d : Eˣ) :
    Subgroup.center N × Factors (F := F) d →* N where
  toFun x := (x.1 : N) * factorsMap iota basis d x.2
  map_one' := by simp
  map_mul' x y := by
    change ((x.1 : N) * (y.1 : N)) * factorsMap iota basis d (x.2 * y.2) =
      ((x.1 : N) * factorsMap iota basis d x.2) *
        ((y.1 : N) * factorsMap iota basis d y.2)
    rw [map_mul]
    have hc : Commute (y.1 : N) (factorsMap iota basis d x.2) :=
      (Subgroup.mem_center_iff.mp y.1.property (factorsMap iota basis d x.2)).symm
    exact hc.mul_mul_mul_comm _ _

theorem centralProduct_injective (hiota : Function.Injective iota) (hneg : (-1 : F) ≠ 1)
    (hcenter : ∀ z : Subgroup.center N,
      (z : N) = 1 ∨ (z : N) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (d : Eˣ) : Function.Injective (centralProduct iota basis d) := by
  apply (injective_iff_map_eq_one (centralProduct iota basis d)).mpr
  intro x hx
  change (x.1 : N) * factorsMap iota basis d x.2 = 1 at hx
  have he : factorsMap iota basis d x.2 = (x.1 : N)⁻¹ := by
    calc
      _ = (x.1 : N)⁻¹ * ((x.1 : N) * factorsMap iota basis d x.2) :=
        (inv_mul_cancel_left _ _).symm
      _ = _ := by rw [hx, mul_one]
  have hx2 : x.2 = 1 := (factorsMap_center iota basis hiota hneg hcenter d x.2).mp
    (by rw [he]; exact (Subgroup.center N).inv_mem x.1.property)
  have hx1 : x.1 = 1 := by
    apply Subtype.ext
    change (x.1 : N) = 1
    simpa only [hx2, map_one, mul_one] using hx
  exact Prod.ext hx1 hx2

theorem centralProduct_proper (d : Eˣ) (hnoncomm : ¬ IsMulCommutative N) :
    (centralProduct iota basis d).range < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (MonoidHom.range_eq_top.mp he) x
  obtain ⟨b, rfl⟩ := (MonoidHom.range_eq_top.mp he) y
  rw [← map_mul, ← map_mul, mul_comm' a b]

def torusGenerator (d : Eˣ) : Subgroup.zpowers d := ⟨d, Subgroup.mem_zpowers d⟩
def rootGenerator : Subgroup.zpowers (Multiplicative.ofAdd (1 : F)) :=
  ⟨Multiplicative.ofAdd 1, Subgroup.mem_zpowers _⟩

theorem original_product_line (hiota : Function.Injective iota)
    (hneg : (-1 : F) ≠ 1)
    (hcenter : ∀ z : Subgroup.center N,
      (z : N) = 1 ∨ (z : N) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (hZ : Nat.card (Subgroup.center N) = 2)
    (hnoncomm : ¬ IsMulCommutative N) (rho : OrdinaryIrreducibleCharacter N)
    (d : Eˣ) (p : ℕ) [CharP F p] (hp : p.Prime) (hodd : Odd p)
    (hd : orderOf d = 8) :
    ∃ e : (Subgroup.center N × Factors (F := F) d) ≃*
        (centralProduct iota basis d).range,
      (∀ x, (e x : N) = centralProduct iota basis d x) ∧
      (centralProduct iota basis d).range < ⊤ ∧
      ∃ beta : (centralProduct iota basis d).range →* ℂˣ,
        (∀ z, beta (e (z, 1)) = rho.centralCharacter z) ∧
        beta (e (1, torusGenerator d, 1)) = complexRoot 8 ∧
        beta (e (1, 1, rootGenerator (F := F))) = complexRoot p ∧
        characterField (fun x => (beta x : ℂ)) = cyclotomicField (8 * p) := by
  have hepsilon (z : Subgroup.center N) :
      (rho.centralCharacter z : ℂ) = 1 ∨ (rho.centralCharacter z : ℂ) = -1 := by
    have hzpow : z ^ 2 = 1 := by simpa only [hZ] using (pow_card_eq_one' (x := z))
    have hunit : rho.centralCharacter z ^ 2 = 1 := by rw [← map_pow, hzpow, map_one]
    exact sq_eq_one_iff.mp (by simpa using congrArg (fun w : ℂˣ => (w : ℂ)) hunit)
  have hcg : orderOf (torusGenerator d) = 8 :=
    (orderOf_injective (Subgroup.zpowers d).subtype Subtype.val_injective _).symm.trans hd
  have hug : orderOf (rootGenerator (F := F)) = p := by
    rw [← orderOf_injective
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : F))).subtype Subtype.val_injective]
    exact CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p)
  have hcop : Nat.Coprime 8 p := by simpa using hodd.coprime_two_left.pow_left 3
  obtain ⟨beta0, hz, ht, hu, hf⟩ := CyclicCarrierValueField.exists_product_line
    rho.centralCharacter hepsilon (torusGenerator d)
    (E7DiagonalPrimeLeviR44.generator_spans d)
    (rootGenerator (F := F))
    (E7DiagonalPrimeLeviR44.generator_spans (Multiplicative.ofAdd (1 : F)))
    (by decide : 0 < 8) hp.pos hcop (complexRoot 8) (complexRoot p)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 8 (by decide)))
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive p hp.ne_zero)) hcg hug
  let e := MonoidHom.ofInjective (centralProduct_injective iota basis hiota hneg hcenter d)
  refine ⟨e, (fun _ => rfl), centralProduct_proper iota basis d hnoncomm,
    CyclicCarrierValueField.transport e beta0, ?_, ?_, ?_, ?_⟩
  · intro z
    simpa only [CyclicCarrierValueField.transport_apply] using hz z
  · simpa only [CyclicCarrierValueField.transport_apply] using ht
  · simpa only [CyclicCarrierValueField.transport_apply] using hu
  · exact (CyclicCarrierValueField.transport_field e beta0).trans hf

end Feit.HigherBPairedPrimeProductLineR54
