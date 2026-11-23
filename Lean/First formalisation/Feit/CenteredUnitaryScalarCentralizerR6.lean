import Feit.CenteredUnitaryScalarBlocksR6
import Feit.CenteredUnitaryScalarElementR5

/-!
The literal scalar centralizer in every positive signed-unitary filtered group
is a product of the actual centered subfamily unitary groups. The chosen scalar
is an actual quadratic norm-one unit. This supplies the U1/U2 geometry of
uniform_staircases.tex154--162, without assuming a character or its radical.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarCentralizerR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 CenteredUnitaryScalarBlocksR6
open CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open CenteredUnitaryScalarCentralizerR3
open WeightedZeroGradeBlocksR3 WeightedScalarBlockFiltrationR5
open WeightedUnipotentSubgroupsR2 MatrixWeightTracePairingR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

abbrev ProductFiltered (t : ℤ) (ht : 0 < t) := ∀ a : Weight (color lengths s₀),
  unitaryFiltration F K hquad (fiberLengths lengths s₀ a) t ht

def forgetFactors (t : ℤ) (ht : 0 < t) : ProductFiltered F K hquad lengths s₀ t ht →*
    FilteredProduct (color lengths s₀) (weights lengths) K t ht where
  toFun u a := fiberFiltrationEquiv lengths s₀ K a t ht ⟨(u a).val, (u a).property.2⟩
  map_one' := by funext a; exact map_one (fiberFiltrationEquiv lengths s₀ K a t ht)
  map_mul' u v := by
    funext a
    exact map_mul (fiberFiltrationEquiv lengths s₀ K a t ht)
      ⟨(u a).val, (u a).property.2⟩ ⟨(v a).val, (v a).property.2⟩

def blockHom (t : ℤ) (ht : 0 < t) : ProductFiltered F K hquad lengths s₀ t ht →*
    unitaryFiltration F K hquad lengths t ht where
  toFun u := ⟨(filteredHom (color lengths s₀) (weights lengths) K t ht
      (forgetFactors F K hquad lengths s₀ t ht u)).val, by
    constructor
    · change (filteredHom (color lengths s₀) (weights lengths) K t ht
        (forgetFactors F K hquad lengths s₀ t ht u)).val ∈ unitarySubgroup F K hquad lengths
      apply (mem_unitarySubgroup F K hquad lengths _).mpr
      change IsHUnitary F K hquad lengths
        (blocksHom K lengths s₀ (fun a => (u a).val.val))
      exact (isHUnitary_blocksHom_iff F K hquad lengths s₀ _).mpr
        (fun a => (mem_unitarySubgroup F K hquad (fiberLengths lengths s₀ a) _).mp
          (u a).property.1)
    · exact (filteredHom (color lengths s₀) (weights lengths) K t ht
        (forgetFactors F K hquad lengths s₀ t ht u)).property⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg (fun z : unitSubgroup K (weights lengths) t ht => z.val) (map_one
      ((filteredHom (color lengths s₀) (weights lengths) K t ht).comp
        (forgetFactors F K hquad lengths s₀ t ht)))
  map_mul' u v := by
    apply Subtype.ext
    exact congrArg (fun z : unitSubgroup K (weights lengths) t ht => z.val) (map_mul
      ((filteredHom (color lengths s₀) (weights lengths) K t ht).comp
        (forgetFactors F K hquad lengths s₀ t ht)) u v)

@[simp] theorem blockHom_val (t : ℤ) (ht : 0 < t)
    (u : ProductFiltered F K hquad lengths s₀ t ht) :
    (blockHom F K hquad lengths s₀ t ht u).val.val =
      blocksHom K lengths s₀ (fun a => (u a).val.val) := rfl

theorem blockHom_injective (t : ℤ) (ht : 0 < t) :
    Function.Injective (blockHom F K hquad lengths s₀ t ht) := by
  intro u v h
  have he0 := congrArg (fun z : unitaryFiltration F K hquad lengths t ht => z.val.val) h
  rw [blockHom_val, blockHom_val] at he0
  have he := blocksHom_injective K lengths s₀ he0
  funext a
  exact Subtype.ext (Units.ext (congrFun he a))

theorem blockHom_range_iff (t : ℤ) (ht : 0 < t)
    (u : unitaryFiltration F K hquad lengths t ht) :
    u ∈ (blockHom F K hquad lengths s₀ t ht).range ↔
      u.val.val ∈ grade K (color lengths s₀) 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [blockHom_val]
    exact blocksHom_mem K lengths s₀ _
  · intro hu
    let u' : unitSubgroup K (weights lengths) t ht := ⟨u.val, u.property.2⟩
    obtain ⟨v, hv⟩ := (filteredHom_range_iff (color lengths s₀) (weights lengths) K t ht u').mpr hu
    let b := fun a => (fiberFiltrationEquiv lengths s₀ K a t ht).symm (v a)
    have hb : blocksHom K lengths s₀ (fun a => (b a).val.val) = u.val.val := by
      have he : filteredHom (color lengths s₀) (weights lengths) K t ht
          (fun a => fiberFiltrationEquiv lengths s₀ K a t ht (b a)) = u' := by
        simpa only [b, MulEquiv.apply_symm_apply] using hv
      exact congrArg (fun z => z.val.val) he
    have hunit : ∀ a, IsHUnitary F K hquad (fiberLengths lengths s₀ a) (b a).val.val := by
      apply (isHUnitary_blocksHom_iff F K hquad lengths s₀ _).mp
      rw [hb]
      exact (mem_unitarySubgroup F K hquad lengths _).mp u.property.1
    let w : ProductFiltered F K hquad lengths s₀ t ht := fun a =>
      ⟨(b a).val, ⟨(mem_unitarySubgroup F K hquad (fiberLengths lengths s₀ a) _).mpr
        (hunit a), (b a).property⟩⟩
    refine ⟨w, Subtype.ext (Units.ext ?_)⟩
    exact hb

/-- The exact scalar from the existing signed-unitary construction. -/
def centralizer (x : normOneUnits F K hquad) (t : ℤ) (ht : 0 < t) :
    Subgroup (unitaryFiltration F K hquad lengths t ht) :=
  (Subgroup.centralizer {CenteredUnitaryScalarElementR5.scalarHom F K hquad lengths s₀ x}).subgroupOf
    (unitaryFiltration F K hquad lengths t ht)

theorem scalarHom_eq_linear (x : normOneUnits F K hquad) :
    CenteredUnitaryScalarElementR5.scalarHom F K hquad lengths s₀ x =
      CenteredLinearScalarElementR5.scalarHom K lengths s₀ x.val := by
  apply Units.ext
  change CenteredBlockScalarCentralizerR3.blockScalar lengths
      (fun s => ((CenteredUnitaryScalarElementR5.coordinates F K hquad s₀ x s).val : K)) =
    CenteredBlockScalarCentralizerR3.blockScalar lengths
      (fun s => (CenteredLinearScalarElementR5.coordinates K s₀ x.val s : K))
  congr 1
  funext s
  by_cases hs : s = s₀ <;> simp [CenteredUnitaryScalarElementR5.coordinates,
    CenteredLinearScalarElementR5.coordinates, hs]

theorem mem_centralizer_iff (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (t : ℤ) (ht : 0 < t) (u : unitaryFiltration F K hquad lengths t ht) :
    u ∈ centralizer F K hquad lengths s₀ x t ht ↔
      u.val.val ∈ grade K (color lengths s₀) 0 := by
  change u.val ∈ Subgroup.centralizer {CenteredUnitaryScalarElementR5.scalarHom F K hquad lengths s₀ x} ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff, scalarHom_eq_linear]
  have hxv : x.val ≠ 1 := fun h => hx (Subtype.ext h)
  rw [← scalar_commutes_iff K lengths s₀ x.val hxv u.val.val]
  exact ⟨fun h => congrArg Units.val h.symm, fun h => Units.ext h.symm⟩

theorem centralizer_eq_range (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (t : ℤ) (ht : 0 < t) :
    centralizer F K hquad lengths s₀ x t ht =
      (blockHom F K hquad lengths s₀ t ht).range := by
  ext u
  rw [mem_centralizer_iff F K hquad lengths s₀ x hx,
    blockHom_range_iff F K hquad lengths s₀]

def centralizerEquiv (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (t : ℤ) (ht : 0 < t) :
    ProductFiltered F K hquad lengths s₀ t ht ≃*
      centralizer F K hquad lengths s₀ x t ht :=
  (MonoidHom.ofInjective (blockHom_injective F K hquad lengths s₀ t ht)).trans
    (MulEquiv.subgroupCongr (centralizer_eq_range F K hquad lengths s₀ x hx t ht).symm)

@[simp] theorem centralizerEquiv_val (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (t : ℤ) (ht : 0 < t) (u : ProductFiltered F K hquad lengths s₀ t ht) :
    (centralizerEquiv F K hquad lengths s₀ x hx t ht u).val =
      blockHom F K hquad lengths s₀ t ht u := rfl

end Feit.CenteredUnitaryScalarCentralizerR6
