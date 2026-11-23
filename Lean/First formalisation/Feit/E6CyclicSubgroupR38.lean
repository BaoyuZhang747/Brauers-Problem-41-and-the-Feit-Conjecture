import Feit.PrimeFieldMatrixCarrier
import Feit.FiniteFieldNormLine
import Feit.E8JordanTwoOrderR37
import Feit.CyclicComplexPairingR3

/-! The E6 cyclic subgroup inside the supplied two-factor central cover.
The original fixed-point embedding, its exact diagonal sign kernel, and
the characteristic-two order-eight input remain the cited structural inputs.
No global finiteness of the ambient group or desired subgroup is assumed. -/
noncomputable section
namespace Feit.E6CyclicSubgroupR38
open scoped MatrixGroups
set_option Elab.async false

variable {K F C : Type*} [Field K] [Field F] [Group C]

/-- The literal split torus in the two-dimensional special linear group. -/
def diagonalHom : Kˣ →* SL(2, K) where
  toFun d := SL2BruhatCoordinatesR19.diagonal (d : K) d.ne_zero
  map_one' := by
    apply Subtype.ext
    change (SL2BruhatCoordinatesR19.diagonal ((1 : Kˣ) : K) _ :
      Matrix (Fin 2) (Fin 2) K) = 1
    rw [SL2BruhatCoordinatesR19.diagonal_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    change (SL2BruhatCoordinatesR19.diagonal ((a * b : Kˣ) : K) _ :
      Matrix (Fin 2) (Fin 2) K) =
      (SL2BruhatCoordinatesR19.diagonal (a : K) _ : Matrix (Fin 2) (Fin 2) K) *
      (SL2BruhatCoordinatesR19.diagonal (b : K) _ : Matrix (Fin 2) (Fin 2) K)
    simp only [SL2BruhatCoordinatesR19.diagonal_coe, Units.val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The first diagonal entry retains the original unit. -/
theorem diagonalHom_injective : Function.Injective (diagonalHom (K := K)) := by
  intro a b h
  apply Units.ext
  change SL2BruhatCoordinatesR19.diagonal (a : K) a.ne_zero =
    SL2BruhatCoordinatesR19.diagonal (b : K) b.ne_zero at h
  have he := congrArg (fun A : SL(2, K) => (A : Matrix (Fin 2) (Fin 2) K) 0 0) h
  simpa [SL2BruhatCoordinatesR19.diagonal_coe] using he

/-- The same two-factor map on the diagonal and unipotent subgroups. -/
def carrier (j : SL(2, K) × SL(2, F) →* C) : Kˣ × Multiplicative F →* C :=
  j.comp (diagonalHom.prodMap SL2BruhatCoordinatesR19.upperHom)

/-- The supplied diagonal sign kernel misses this actual carrier. -/
theorem carrier_injective (j : SL(2, K) × SL(2, F) →* C)
    (hneg : (-1 : F) ≠ 1)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1) :
    Function.Injective (carrier j) := by
  apply (injective_iff_map_eq_one (carrier j)).mpr
  intro x hx
  change j (diagonalHom x.1, SL2BruhatCoordinatesR19.upperHom x.2) = 1 at hx
  rcases (hker _).mp hx with h | ⟨_, h⟩
  · apply Prod.ext
    · apply diagonalHom_injective
      simpa only [map_one, Prod.fst_one] using congrArg Prod.fst h
    · apply MatrixNormCarrier.unipotent_injective
      simpa only [SL2BruhatCoordinatesR19.upperHom, map_one, Prod.snd_one] using congrArg Prod.snd h
  · have he : (1 : F) = -1 := by
      simpa [SL2BruhatCoordinatesR19.upperHom_apply,
        SL2BruhatCoordinatesR19.upper_coe] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 0) h
    exact (hneg he.symm).elim

/-- A line on the SAME cyclic subgroup, with the prescribed standard value. -/
theorem prescribed_line (a0 : C) (n : ℕ) (hn : 0 < n) (ha : orderOf a0 = n) :
    ∃ lam : Subgroup.zpowers a0 →* ℂˣ,
      lam ⟨a0, Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot n ∧
      characterField (fun x => (lam x : ℂ)) = cyclotomicField n := by
  let g : Subgroup.zpowers a0 := ⟨a0, Subgroup.mem_zpowers a0⟩
  have hg : ∀ x : Subgroup.zpowers a0, x ∈ Subgroup.zpowers g := by
    intro x
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨z, Subtype.ext hz⟩
  have horder : orderOf g = n :=
    (orderOf_injective (Subgroup.zpowers a0).subtype Subtype.val_injective g).symm.trans ha
  have hroot : IsPrimitiveRoot (CyclicComplexPairingR3.complexRoot n : ℂ) n :=
    IsPrimitiveRoot.coe_units_iff.mpr (CyclicComplexPairingR3.complexRoot_primitive n hn.ne')
  refine ⟨CyclicCarrierValueField.cyclicLine g hg _ hroot horder, ?_, ?_⟩
  · exact CyclicCarrierValueField.cyclicLine_generator _ _ _ _ _
  · exact CyclicCarrierValueField.cyclicLine_field _ _ hn _ _ _

/-- The four odd-characteristic choices in the original E6 construction. -/
theorem exists_original_generator [Finite K] (p B : ℕ) [CharP F p]
    (hp : p.Prime) (hodd : Odd p) (hK : Nat.card K = p ^ 2)
    (hB : (p = 3 ∧ (B = 4 ∨ B = 8)) ∨ (5 ≤ p ∧ (B = 12 ∨ B = 24)))
    (j : SL(2, K) × SL(2, F) →* C)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1) :
    ∃ d : Kˣ, orderOf d = B ∧ ∃ a0 : C,
      a0 = j (diagonalHom d, SL2BruhatCoordinatesR19.upper (1 : F)) ∧
      orderOf a0 = B * p ∧ ∃ lam : Subgroup.zpowers a0 →* ℂˣ,
      lam ⟨a0, Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot (B * p) ∧
      characterField (fun x => (lam x : ℂ)) = cyclotomicField (B * p) := by
  have hp2 : 2 < p := by
    rcases hB with ⟨hp3, _⟩ | ⟨hp5, _⟩ <;> omega
  letI : Fact (2 < p) := ⟨hp2⟩
  have hBpos : 0 < B := by
    rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> rcases hB with rfl | rfl <;> norm_num
  have hdiv : B ∣ PrimeFieldMatrixCarrier.torusOrder p := by
    rcases hB with ⟨rfl, hB⟩ | ⟨hp5, hB⟩
    · rcases hB with rfl | rfl <;> norm_num [PrimeFieldMatrixCarrier.torusOrder]
    · have hp3 : p ≠ 3 := by omega
      rcases hB with rfl | rfl <;> norm_num [PrimeFieldMatrixCarrier.torusOrder, hp3]
  have hcop : Nat.Coprime B p := by
    rcases hB with ⟨rfl, hB⟩ | ⟨hp5, hB⟩
    · rcases hB with rfl | rfl <;> norm_num
    · have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
      have h3 : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
        intro h
        rcases (Nat.dvd_prime hp).mp h with h | h <;> omega)
      rcases hB with rfl | rfl
      · change Nat.Coprime (2 * 2 * 3) p
        simpa only [Nat.coprime_mul_iff_left] using And.intro (And.intro h2 h2) h3
      · change Nat.Coprime (2 * 2 * 2 * 3) p
        simpa only [Nat.coprime_mul_iff_left] using
          And.intro (And.intro (And.intro h2 h2) h2) h3
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order K (B := B)
    (by simpa only [hK] using hdiv.trans (PrimeFieldMatrixCarrier.torusOrder_dvd p hp hodd))
  have hinj := carrier_injective j (CharP.neg_one_ne_one (R := F) p) hker
  have hu : orderOf (Multiplicative.ofAdd (1 : F)) = p :=
    (orderOf_ofAdd_eq_addOrderOf (1 : F)).trans
      (CharP.eq F (CharP.addOrderOf_one F) inferInstance)
  let a0 : C := j (diagonalHom d, SL2BruhatCoordinatesR19.upper (1 : F))
  have hcarrier : carrier j (d, Multiplicative.ofAdd (1 : F)) = a0 := by
    change j (diagonalHom d, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd (1 : F))) =
      j (diagonalHom d, SL2BruhatCoordinatesR19.upper (1 : F))
    exact congrArg (fun v : SL(2, F) => j (diagonalHom d, v))
      (SL2BruhatCoordinatesR19.upperHom_apply (Multiplicative.ofAdd (1 : F)))
  have ha : orderOf a0 = B * p := by
    rw [← hcarrier, orderOf_injective (carrier j) hinj, Prod.orderOf_mk, hd, hu]
    exact hcop.lcm_eq_mul
  obtain ⟨lam, hlam, hfield⟩ := prescribed_line a0 (B * p) (Nat.mul_pos hBpos hp.pos) ha
  exact ⟨d, hd, a0, rfl, ha, lam, hlam, hfield⟩

/-- The cited order-eight element and commuting order-three torus give the
same characteristic-two cyclic subgroup and its prescribed line. -/
theorem eight_three_generator_line (u t : C) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) :
    orderOf (u * t) = 24 ∧ ∃ lam : Subgroup.zpowers (u * t) →* ℂˣ,
      lam ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ = CyclicComplexPairingR3.complexRoot 24 ∧
      characterField (fun x => (lam x : ℂ)) = cyclotomicField 24 := by
  have ha : orderOf (u * t) = 24 := by
    have hcop : (orderOf u).Coprime (orderOf t) := by rw [hu, ht]; decide
    simpa only [hu, ht] using hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
  exact ⟨ha, prescribed_line (u * t) 24 (by decide) ha⟩

end Feit.E6CyclicSubgroupR38
