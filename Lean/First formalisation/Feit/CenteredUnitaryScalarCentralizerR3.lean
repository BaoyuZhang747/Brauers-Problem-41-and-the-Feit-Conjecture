import Feit.CenteredUnitaryBlockScalarsR3
import Feit.CenteredInvertibleCentralizerR3
import Feit.CenteredUnitaryFiltrationR2

/-! A product of actual norm-one field-unit groups parametrizes the signed
unitary degree-zero centralizer of distinct centered Jordan strings. This
is an explicit finite-group statement, not algebraic connectedness. -/

noncomputable section
namespace Feit.CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryBlockScalarsR3 CenteredInvertibleCentralizerR3
open CenteredBlockScalarCentralizerR3 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open QuadraticFiniteFieldTraceOneR2 CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- The actual multiplicative quadratic conjugate product on field units. -/
def conjugateProduct : Kˣ →* Kˣ :=
  (Units.map (sigma F K hquad).toMonoidHom) * MonoidHom.id Kˣ

/-- Units satisfying the literal quadratic norm-one equation. -/
def normOneUnits : Subgroup Kˣ := (conjugateProduct F K hquad).ker

@[simp] theorem mem_normOneUnits (c : Kˣ) :
    c ∈ normOneUnits F K hquad ↔ sigma F K hquad (c : K) * (c : K) = 1 := by
  change conjugateProduct F K hquad c = 1 ↔ _
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Forget the proved norm-one equations, retaining the actual field units. -/
def forgetNormOne : (S → normOneUnits F K hquad) →* (S → Kˣ) where
  toFun c s := (c s).val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual block-scalar matrix unit attached to norm-one coordinates. -/
def normOneScalarHom : (S → normOneUnits F K hquad) →* (SourceMatrix K lengths)ˣ :=
  (scalarUnitHom lengths).comp (forgetNormOne F K hquad)

@[simp] theorem normOneScalarHom_val (c : S → normOneUnits F K hquad) :
    (normOneScalarHom F K hquad lengths c).val =
      blockScalar lengths (fun s => ((c s).val : K)) := rfl

theorem normOneScalarHom_injective (hp : ∀ s, 0 < lengths s) :
    Function.Injective (normOneScalarHom F K hquad lengths) := by
  intro c d h
  have he := scalarUnitHom_injective lengths hp h
  funext s
  exact Subtype.ext (congrFun he s)

/-- The actual unitary subgroup intersected with the actual scalar-unit range. -/
def unitaryCentralizer : Subgroup (SourceMatrix K lengths)ˣ :=
  unitarySubgroup F K hquad lengths ⊓ (scalarUnitHom (K := K) lengths).range

/-- Distinct positive string lengths identify this subgroup with the
literal degree-zero unitary Jordan centralizer. -/
theorem mem_unitaryCentralizer_iff (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (u : (SourceMatrix K lengths)ˣ) :
    u ∈ unitaryCentralizer F K hquad lengths ↔
      IsHUnitary F K hquad lengths u.val ∧ u.val ∈ grade K (weights lengths) 0 ∧
        shiftOperator lengths K * u.val = u.val * shiftOperator lengths K := by
  rw [unitaryCentralizer, Subgroup.mem_inf, mem_unitarySubgroup,
    CenteredInvertibleCentralizerR3.mem_range_iff lengths hl hp u]

theorem normOneScalarHom_mem (hp : ∀ s, 0 < lengths s)
    (c : S → normOneUnits F K hquad) :
    normOneScalarHom F K hquad lengths c ∈ unitaryCentralizer F K hquad lengths := by
  constructor
  · change normOneScalarHom F K hquad lengths c ∈ unitarySubgroup F K hquad lengths
    rw [mem_unitarySubgroup, normOneScalarHom_val]
    apply (isHUnitary_blockScalar_iff F K hquad lengths hp _).mpr
    intro s
    exact (mem_normOneUnits F K hquad (c s).val).mp (c s).property
  · exact ⟨forgetNormOne F K hquad c, rfl⟩

theorem exists_normOne_scalars (hp : ∀ s, 0 < lengths s)
    (u : unitaryCentralizer F K hquad lengths) :
    ∃ c : S → normOneUnits F K hquad, normOneScalarHom F K hquad lengths c = u.val := by
  obtain ⟨c, hc⟩ := u.property.2
  have hu := (mem_unitarySubgroup F K hquad lengths u.val).mp u.property.1
  rw [← hc] at hu
  have hn := (isHUnitary_blockScalar_iff F K hquad lengths hp (fun s => (c s : K))).mp hu
  refine ⟨fun s => ⟨c s, (mem_normOneUnits F K hquad (c s)).mpr (hn s)⟩, ?_⟩
  exact hc

/-- The product parametrization lands in the actual centralizer subgroup. -/
def centralizerHom (hp : ∀ s, 0 < lengths s) :
    (S → normOneUnits F K hquad) →* unitaryCentralizer F K hquad lengths :=
  (normOneScalarHom F K hquad lengths).codRestrict _
    (normOneScalarHom_mem F K hquad lengths hp)

theorem centralizerHom_bijective (hp : ∀ s, 0 < lengths s) :
    Function.Bijective (centralizerHom F K hquad lengths hp) := by
  constructor
  · intro c d h
    exact normOneScalarHom_injective F K hquad lengths hp (congrArg Subtype.val h)
  · intro u
    obtain ⟨c, hc⟩ := exists_normOne_scalars F K hquad lengths hp u
    exact ⟨c, Subtype.ext hc⟩

/-- Exact finite-point group equivalence. It is independent of any claim
about algebraic tori or connectedness. -/
def centralizerEquiv (hp : ∀ s, 0 < lengths s) :
    (S → normOneUnits F K hquad) ≃* unitaryCentralizer F K hquad lengths :=
  MulEquiv.ofBijective (centralizerHom F K hquad lengths hp)
    (centralizerHom_bijective F K hquad lengths hp)

@[simp] theorem centralizerEquiv_val (hp : ∀ s, 0 < lengths s)
    (c : S → normOneUnits F K hquad) :
    (centralizerEquiv F K hquad lengths hp c).val.val =
      blockScalar lengths (fun s => ((c s).val : K)) := rfl

/-- Determinant retains the actual block lengths as exponents. -/
theorem determinant_coordinates (hp : ∀ s, 0 < lengths s)
    (c : S → normOneUnits F K hquad) :
    (centralizerEquiv F K hquad lengths hp c).val.val.det =
      ∏ s, ((c s).val : K) ^ lengths s := by
  rw [centralizerEquiv_val]
  exact det_blockScalar lengths (fun s => ((c s).val : K))

end Feit.CenteredUnitaryScalarCentralizerR3
