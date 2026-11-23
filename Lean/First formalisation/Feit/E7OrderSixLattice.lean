import Feit.A7E7CartanCoordinates

/-! The literal A2^3 centralizer coroot lattice in the order-six E7 calculation.
Coordinates are coefficients of the checked Bourbaki E7 simple-coroot basis.
Only integer lattices and their actual quotient groups are constructed here;
no algebraic group or centralizer identification is an input or conclusion. -/

noncomputable section
namespace Feit.E7OrderSixLattice
open scoped BigOperators

abbrev Lattice := Fin 7 → ℤ

def affineRoot : Lattice := ![-2, -2, -3, -4, -3, -2, -1]
def centralVector : Lattice := ![0, -1, 0, -2, -3, -2, -1]

/-- Ordered pairs are (alpha0,alpha1), (alpha2,alpha4), (alpha6,alpha7). -/
def rootVector : Fin 6 → Lattice :=
  ![affineRoot, ![1,0,0,0,0,0,0], ![0,1,0,0,0,0,0],
    ![0,0,0,1,0,0,0], ![0,0,0,0,0,1,0], ![0,0,0,0,0,0,1]]

def rootMap : (Fin 6 → ℤ) →+ Lattice where
  toFun c := ∑ i, c i • rootVector i
  map_zero' := by simp
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]

def rootLattice : AddSubgroup Lattice := rootMap.range
def totalLattice : AddSubgroup Lattice := rootLattice ⊔ AddSubgroup.zmultiples centralVector

theorem rootMap_coordinates (c : Fin 6 → ℤ) :
    rootMap c = ![-2*c 0+c 1, -2*c 0+c 2, -3*c 0, -4*c 0+c 3,
      -3*c 0, -2*c 0+c 4, -c 0+c 5] := by
  funext i
  fin_cases i <;> simp [rootMap, rootVector, affineRoot, Fin.sum_univ_succ, Fin.succ] <;> ring

theorem mem_rootLattice (x : Lattice) :
    x ∈ rootLattice ↔ x 2 = x 4 ∧ (3 : ℤ) ∣ x 2 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [rootMap_coordinates]
    exact ⟨rfl, ⟨-c 0, by simp⟩⟩
  · rintro ⟨he, k, hk⟩
    refine ⟨![-k, x 0-2*k, x 1-2*k, x 3-4*k, x 5-2*k, x 6-k], ?_⟩
    rw [rootMap_coordinates]
    funext i
    fin_cases i <;> simp <;> omega

theorem mem_totalLattice (x : Lattice) :
    x ∈ totalLattice ↔ (3 : ℤ) ∣ x 2 ∧ (3 : ℤ) ∣ x 4 := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    obtain ⟨he, hd⟩ := (mem_rootLattice y).mp hy
    change (3 : ℤ) ∣ y 2 + k * centralVector 2 ∧ (3 : ℤ) ∣ y 4 + k * centralVector 4
    simpa [centralVector, ← he, mul_comm] using And.intro hd (dvd_add hd (dvd_mul_right 3 (-k)))
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let k : ℤ := a-b
    refine AddSubgroup.mem_sup.mpr ⟨x-k • centralVector, ?_, k • centralVector,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩, sub_add_cancel _ _⟩
    apply (mem_rootLattice _).mpr
    change x 2 - k * centralVector 2 = x 4 - k * centralVector 4 ∧
      (3 : ℤ) ∣ x 2 - k * centralVector 2
    change x 2 - k * 0 = x 4 - k * (-3) ∧ (3 : ℤ) ∣ x 2 - k * 0
    constructor
    · dsimp [k]; omega
    · simpa using (show (3 : ℤ) ∣ x 2 from ⟨a, ha⟩)

/-- Literal residual coordinates (alpha3,alpha5), reduced modulo three. -/
def residue : Lattice →+ (ZMod 3 × ZMod 3) where
  toFun x := (x 2, x 4)
  map_zero' := by simp
  map_add' x y := by simp

theorem totalLattice_eq_kernel : totalLattice = residue.ker := by
  ext x
  rw [mem_totalLattice]
  change _ ↔ ((x 2 : ZMod 3), (x 4 : ZMod 3)) = (0, 0)
  rw [Prod.mk.injEq]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

theorem residue_surjective : Function.Surjective residue := by
  rintro ⟨a,b⟩
  refine ⟨![0,0,(a.val : ℤ),0,(b.val : ℤ),0,0], ?_⟩
  simp [residue]

def totalQuotientEquiv : Lattice ⧸ totalLattice ≃+ (ZMod 3 × ZMod 3) :=
  (QuotientAddGroup.quotientAddEquivOfEq totalLattice_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective residue residue_surjective)

theorem total_index : totalLattice.index = 9 := by
  rw [totalLattice_eq_kernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr residue_surjective]
  simp

/-- This is proved below to be the actual saturation of the six-root lattice. -/
def saturatedLattice : AddSubgroup Lattice where
  carrier := {x | x 2 = x 4}
  zero_mem' := rfl
  add_mem' hx hy := by simpa using congrArg₂ (· + ·) hx hy
  neg_mem' hx := by simpa using congrArg Neg.neg hx

theorem root_le_saturated : rootLattice ≤ saturatedLattice := by
  intro x hx
  exact ((mem_rootLattice x).mp hx).1

theorem mem_saturated_iff_multiple (x : Lattice) :
    x ∈ saturatedLattice ↔ ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x ∈ rootLattice := by
  constructor
  · intro hx
    refine ⟨3, by decide, (mem_rootLattice _).mpr ?_⟩
    exact ⟨congrArg (3 * ·) hx, ⟨x 2, rfl⟩⟩
  · rintro ⟨n, hn, hx⟩
    have he := ((mem_rootLattice _).mp hx).1
    change (n : ℤ) * x 2 = (n : ℤ) * x 4 at he
    exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn) he

def saturatedResidue : saturatedLattice →+ ZMod 3 where
  toFun x := x.1 2
  map_zero' := by simp
  map_add' x y := by simp

theorem saturatedResidue_surjective : Function.Surjective saturatedResidue := by
  intro a
  refine ⟨⟨![0,0,(a.val : ℤ),0,(a.val : ℤ),0,0], rfl⟩, ?_⟩
  simp [saturatedResidue]

theorem root_comap_eq_kernel :
    rootLattice.comap saturatedLattice.subtype = saturatedResidue.ker := by
  ext x
  change x.1 ∈ rootLattice ↔ (x.1 2 : ZMod 3) = 0
  rw [mem_rootLattice, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact and_iff_right x.2

def saturatedQuotientEquiv :
    saturatedLattice ⧸ rootLattice.comap saturatedLattice.subtype ≃+ ZMod 3 :=
  (QuotientAddGroup.quotientAddEquivOfEq root_comap_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective saturatedResidue saturatedResidue_surjective)

theorem saturated_index : (rootLattice.comap saturatedLattice.subtype).index = 3 := by
  rw [root_comap_eq_kernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr saturatedResidue_surjective]
  simp

end Feit.E7OrderSixLattice
