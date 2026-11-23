import Feit.ConductorWidthMonomialNormalForm
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # A literal cyclic normal subgroup with abelian quotient

The subgroup consists of scalar signs times powers of the cyclotomic
diagonal. The normal-form multiplication puts every commutator in it.
For odd modulus it is cyclic, as a homomorphic image of C₂ × C_m.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators commutatorElement

variable (m : ℕ) [NeZero m] {S : Type*} [CommGroup S]
  (signsHom : S →* (UnitIndex m →* QuadraticSigns))

def scalarCyclicHom : QuadraticSigns × Multiplicative (ZMod m) →* Ambient m where
  toFun x := normalForm m signsHom x.1 x.2.toAdd 1 1
  map_one' := normalForm_one m signsHom
  map_mul' x y := by
    rw [normalForm_mul]
    simp only [map_one, MonoidHom.one_apply, mul_one, Units.val_one]
    rfl

def scalarCyclicAmbient : Subgroup (Ambient m) := (scalarCyclicHom m signsHom).range

theorem normalForm_mem_scalarCyclicAmbient (ε : QuadraticSigns) (j : ZMod m) :
    normalForm m signsHom ε j 1 1 ∈ scalarCyclicAmbient m signsHom :=
  ⟨(ε, Multiplicative.ofAdd j), rfl⟩

theorem scalarCyclicAmbient_isCyclic (hm : Nat.Coprime 2 m) :
    IsCyclic (scalarCyclicAmbient m signsHom) := by
  haveI : IsCyclic (QuadraticSigns × Multiplicative (ZMod m)) := by
    apply Group.isCyclic_prod_iff.mpr
    refine ⟨inferInstance, inferInstance, ?_⟩
    simpa only [QuadraticSigns, Complex.card_rootsOfUnity, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card] using hm
  exact isCyclic_of_surjective (scalarCyclicHom m signsHom).rangeRestrict
    (scalarCyclicHom m signsHom).rangeRestrict_surjective

theorem normalForm_commutator_mem_scalar (ε δ : QuadraticSigns) (j k : ZMod m)
    (s t : S) (b c : UnitIndex m) :
    ⁅normalForm m signsHom ε j s b, normalForm m signsHom δ k t c⁆ ∈
      scalarCyclicAmbient m signsHom := by
  rw [commutatorElement_def, normalForm_mul, normalForm_inv, normalForm_mul,
    normalForm_inv, normalForm_mul]
  have hs : s * t * s⁻¹ * t⁻¹ = 1 := by simp [mul_assoc, mul_left_comm, mul_comm]
  have hb : b * c * b⁻¹ * c⁻¹ = 1 := by simp [mul_assoc, mul_left_comm, mul_comm]
  rw [hs, hb]
  exact normalForm_mem_scalarCyclicAmbient m signsHom _ _

def scalarCyclicSubgroup : Subgroup (signedGroup m (fun s a => signsHom s a)) :=
  (scalarCyclicAmbient m signsHom).comap (signedGroup m (fun s a => signsHom s a)).subtype

theorem commutator_le_scalarCyclicSubgroup :
    commutator (signedGroup m (fun s a => signsHom s a)) ≤ scalarCyclicSubgroup m signsHom := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨ε, j, s, b, hx⟩ := signedGroup_exists_normalForm m signsHom x
  obtain ⟨δ, k, t, c, hy⟩ := signedGroup_exists_normalForm m signsHom y
  change ⁅(x : Ambient m), (y : Ambient m)⁆ ∈ scalarCyclicAmbient m signsHom
  rw [hx, hy]
  exact normalForm_commutator_mem_scalar m signsHom ε δ j k s t b c

theorem scalarCyclicSubgroup_normal : (scalarCyclicSubgroup m signsHom).Normal :=
  Subgroup.Normal.of_commutator_le _ (commutator_le_scalarCyclicSubgroup m signsHom)

theorem scalarCyclicSubgroup_isCyclic (hm : Nat.Coprime 2 m) :
    IsCyclic (scalarCyclicSubgroup m signsHom) := by
  letI := scalarCyclicAmbient_isCyclic m signsHom hm
  let f : scalarCyclicSubgroup m signsHom →* scalarCyclicAmbient m signsHom :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  apply isCyclic_of_injective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : scalarCyclicAmbient m signsHom => (z : Ambient m)) h

theorem signedGroup_metabelian (hm : Nat.Coprime 2 m) :
    derivedSeries (signedGroup m (fun s a => signsHom s a)) 2 = ⊥ := by
  letI := scalarCyclicSubgroup_isCyclic m signsHom hm
  rw [show 2 = 1 + 1 from rfl, derivedSeries_succ, derivedSeries_one]
  apply le_antisymm ?_ bot_le
  exact (Subgroup.commutator_mono (commutator_le_scalarCyclicSubgroup m signsHom)
    (commutator_le_scalarCyclicSubgroup m signsHom)).trans
      ((Subgroup.commutator_self_eq_bot_iff.mpr inferInstance).le)

end Feit.ConductorWidth.Monomial
