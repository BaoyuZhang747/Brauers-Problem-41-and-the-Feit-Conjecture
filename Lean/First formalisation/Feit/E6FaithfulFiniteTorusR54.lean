import Feit.E6CyclicSubgroupR38

/-! Original EF6 finite-torus attachment. The selected two-factor embedding,
its diagonal sign kernel and fixedness, or the characteristic-two order-eight
and torus elements, remain the actual geometric inputs. This module derives
central separation for the SAME generator and retains its prescribed line.
It does not replace the actual E6 geometry by a desired matched-pair outcome. -/
noncomputable section
namespace Feit.E6FaithfulFiniteTorusR54
open scoped MatrixGroups
set_option Elab.async false

variable {N : Type*} [Group N]

/-- A central element of the ambient cubic centre lying in the actual D4
subgroup belongs to that subgroup's centre. Its fourth and third powers force
it to be trivial; no coprimality of the generator order with three is used. -/
theorem centre_disjoint_of_four (V : Subgroup N)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hfour : ∀ v : Subgroup.center V, v ^ 4 = 1) :
    Disjoint (Subgroup.center N) V := by
  apply Subgroup.disjoint_def.mpr
  intro z hz hv
  have hz3 : z ^ 3 = 1 := by
    have he := congrArg (fun w : Subgroup.center N => (w : N))
      (pow_card_eq_one' (x := (⟨z, hz⟩ : Subgroup.center N)))
    change z ^ Nat.card (Subgroup.center N) = 1 at he
    simpa only [hcard] using he
  let v : V := ⟨z, hv⟩
  have hvz : v ∈ Subgroup.center V := by
    apply Subgroup.mem_center_iff.mpr
    intro w
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hz (w : N)
  have hz4 : z ^ 4 = 1 := by
    have he := congrArg (fun w : Subgroup.center V => ((w : V) : N))
      (hfour ⟨v, hvz⟩)
    change z ^ 4 = 1 at he
    exact he
  calc
    z = z ^ 3 * z := by rw [hz3, one_mul]
    _ = z ^ 4 := (pow_succ z 3).symm
    _ = 1 := hz4

/-- The odd-characteristic generator remains the literal diagonal/unipotent
image of the retained two-factor construction. Its fixedness, central
separation and faithful line are attached without changing that generator. -/
theorem odd_generator {K F : Type*} [Field K] [Finite K] [Field F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hodd : Odd p) (hp5 : 5 ≤ p)
    (hK : Nat.card K = p ^ 2) (V : Subgroup N) (phi : N ≃* N)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hfour : ∀ v : Subgroup.center V, v ^ 4 = 1)
    (j : SL(2, K) × SL(2, F) →* N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hV : ∀ x, j x ∈ V) (hfix : ∀ x, phi (j x) = j x) :
    ∃ d : Kˣ, orderOf d = 24 ∧ ∃ a0 : N,
      a0 = j (E6CyclicSubgroupR38.diagonalHom d,
        SL2BruhatCoordinatesR19.upper (1 : F)) ∧
      phi a0 = a0 ∧ orderOf a0 = 24 * p ∧
      Disjoint (Subgroup.center N) (Subgroup.zpowers a0) ∧
      ∃ lam : Subgroup.zpowers a0 →* ℂˣ,
        lam ⟨a0, Subgroup.mem_zpowers a0⟩ =
          CyclicComplexPairingR3.complexRoot (24 * p) ∧
        characterField (fun x => (lam x : ℂ)) = cyclotomicField (24 * p) := by
  obtain ⟨d, hd, a0, ha, ho, lam, hlam, hfield⟩ :=
    E6CyclicSubgroupR38.exists_original_generator p 24 hp hodd hK
      (Or.inr ⟨hp5, Or.inr rfl⟩) j hker
  have haV : a0 ∈ V := by rw [ha]; exact hV _
  have hzV : Subgroup.zpowers a0 ≤ V := Subgroup.zpowers_le.mpr haV
  have hdis : Disjoint (Subgroup.center N) (Subgroup.zpowers a0) := by
    apply Subgroup.disjoint_def.mpr
    intro z hz hg
    exact Subgroup.disjoint_def.mp (centre_disjoint_of_four V hcard hfour) hz (hzV hg)
  have hfixed : phi a0 = a0 := by rw [ha]; exact hfix _
  exact ⟨d, hd, a0, ha, hfixed, ho, hdis, lam, hlam, hfield⟩

/-- In characteristic two the actual point subgroup B0*Tminus is disjoint
from Tplus, which contains the cubic centre. The SAME commuting 8-by-3
product and its prescribed line are retained. The later Lang exponent is
kappa=1 in this case; this theorem does not substitute the characteristic. -/
theorem characteristic_two_generator (B Tplus : Subgroup N) (phi : N ≃* N)
    (hZ : Subgroup.center N ≤ Tplus) (hdis : Disjoint Tplus B)
    (u t : N) (huB : u ∈ B) (htB : t ∈ B)
    (hu : orderOf u = 8) (ht : orderOf t = 3) (hcomm : Commute u t)
    (hfu : phi u = u) (hft : phi t = t) :
    phi (u * t) = u * t ∧ orderOf (u * t) = 24 ∧
      Disjoint (Subgroup.center N) (Subgroup.zpowers (u * t)) ∧
      ∃ lam : Subgroup.zpowers (u * t) →* ℂˣ,
        lam ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ =
          CyclicComplexPairingR3.complexRoot 24 ∧
        characterField (fun x => (lam x : ℂ)) = cyclotomicField 24 := by
  obtain ⟨ho, lam, hlam, hfield⟩ :=
    E6CyclicSubgroupR38.eight_three_generator_line u t hu ht hcomm
  have hzB : Subgroup.zpowers (u * t) ≤ B :=
    Subgroup.zpowers_le.mpr (B.mul_mem huB htB)
  have hcentral : Disjoint (Subgroup.center N) (Subgroup.zpowers (u * t)) := by
    apply Subgroup.disjoint_def.mpr
    intro z hz hg
    exact Subgroup.disjoint_def.mp hdis (hZ hz) (hzB hg)
  exact ⟨by rw [map_mul, hfu, hft], ho, hcentral, lam, hlam, hfield⟩

end Feit.E6FaithfulFiniteTorusR54
