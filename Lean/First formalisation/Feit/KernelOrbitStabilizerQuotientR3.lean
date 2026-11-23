import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Data.Setoid.Basic

/-! Kernel orbits inside a single actual group orbit. For a surjective
homomorphism delta : G -> A, these orbits are in bijection with the cosets
of the image of the actual stabilizer in A. This is purely a group-action
statement: no algebraic-group orbit, connectedness or Lang input is used. -/

noncomputable section
namespace Feit.KernelOrbitStabilizerQuotientR3

variable {G A X : Type*} [Group G] [Group A] [MulAction G X]
  (δ : G →* A) (x : X)

/-- The image of the actual point stabilizer under the given homomorphism. -/
def stabilizerImage : Subgroup A := (δ.comp (MulAction.stabilizer G x).subtype).range

/-- The elementary transporter calculation underlying the orbit quotient.
Both directions construct the actual stabilizer or kernel element. -/
theorem kernel_orbit_iff (g h : G) :
    g • x ∈ MulAction.orbit δ.ker (h • x) ↔
      (δ g)⁻¹ * δ h ∈ stabilizerImage δ x := by
  constructor
  · rintro ⟨n, hn⟩
    change (n : G) • (h • x) = g • x at hn
    have hs : g⁻¹ * (n : G) * h ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hn, inv_smul_smul]
    refine ⟨⟨g⁻¹ * (n : G) * h, hs⟩, ?_⟩
    change δ (g⁻¹ * (n : G) * h) = (δ g)⁻¹ * δ h
    simp only [map_mul, map_inv, MonoidHom.mem_ker.mp n.property, mul_one]
  · rintro ⟨s, hs⟩
    change δ (s : G) = (δ g)⁻¹ * δ h at hs
    have hn : g * (s : G) * h⁻¹ ∈ δ.ker := by
      change δ (g * (s : G) * h⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hs]
      simp only [mul_inv_cancel_left, mul_inv_cancel]
    refine ⟨⟨g * (s : G) * h⁻¹, hn⟩, ?_⟩
    change (g * (s : G) * h⁻¹) • (h • x) = g • x
    rw [mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp s.property]

/-- Choose an actual transporter for a point of the given orbit. -/
def orbitRepresentative (y : MulAction.orbit G x) : G := y.property.choose

theorem orbitRepresentative_smul (y : MulAction.orbit G x) :
    orbitRepresentative x y • x = y.val := y.property.choose_spec

/-- The stabilizer-image coset associated with a point of the orbit. -/
def orbitCoset (y : MulAction.orbit G x) : A ⧸ stabilizerImage δ x :=
  QuotientGroup.mk (δ (orbitRepresentative x y))

theorem orbitCoset_eq_iff (y z : MulAction.orbit G x) :
    orbitCoset δ x y = orbitCoset δ x z ↔ MulAction.orbitRel δ.ker _ y z := by
  change (QuotientGroup.mk (δ (orbitRepresentative x y)) : A ⧸ stabilizerImage δ x) =
      QuotientGroup.mk (δ (orbitRepresentative x z)) ↔ y ∈ MulAction.orbit δ.ker z
  rw [QuotientGroup.eq, ← kernel_orbit_iff δ x]
  rw [orbitRepresentative_smul, orbitRepresentative_smul]
  exact MulAction.mem_subgroup_orbit_iff.symm

/-- Although transporters were chosen, the coset of g.x is literally delta(g)S. -/
theorem orbitCoset_smul (g : G) :
    orbitCoset δ x ⟨g • x, MulAction.mem_orbit x g⟩ =
      (QuotientGroup.mk (δ g) : A ⧸ stabilizerImage δ x) := by
  rw [orbitCoset, QuotientGroup.eq, ← kernel_orbit_iff δ x,
    orbitRepresentative_smul]
  exact MulAction.mem_orbit_self (g • x)

theorem orbitCoset_surjective (hδ : Function.Surjective δ) :
    Function.Surjective (orbitCoset δ x) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := hδ a
  exact ⟨⟨g • x, MulAction.mem_orbit x g⟩, orbitCoset_smul δ x g⟩

/-- Literal kernel-orbit relation equals the fibre relation of the coset map. -/
theorem orbitRel_eq_coset_kernel :
    MulAction.orbitRel δ.ker (MulAction.orbit G x) = Setoid.ker (orbitCoset δ x) := by
  ext y z
  exact (orbitCoset_eq_iff δ x y z).symm

/-- The actual kernel orbits in G.x are the actual stabilizer-image cosets.
No commutativity of A or finiteness assumption is needed for the bijection. -/
def kernelOrbitsEquiv (hδ : Function.Surjective δ) :
    MulAction.orbitRel.Quotient δ.ker (MulAction.orbit G x) ≃
      A ⧸ stabilizerImage δ x :=
  (Quotient.congrRight (fun y z => Setoid.ext_iff.mp (orbitRel_eq_coset_kernel δ x) y z)).trans
    (Setoid.quotientKerEquivOfSurjective (orbitCoset δ x) (orbitCoset_surjective δ x hδ))

/-- The number of kernel classes in the given group orbit is the index
of the actual stabilizer image. It also uses Nat.card correctly in infinite cases. -/
theorem card_kernelOrbits_eq_index (hδ : Function.Surjective δ) :
    Nat.card (MulAction.orbitRel.Quotient δ.ker (MulAction.orbit G x)) =
      (stabilizerImage δ x).index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (kernelOrbitsEquiv δ x hδ)

/-- A proved identification of the stabilizer image can be substituted in
the count, without replacing the orbit count by an input assumption. -/
theorem card_kernelOrbits_eq_index_of_image (hδ : Function.Surjective δ)
    (H : Subgroup A) (hH : stabilizerImage δ x = H) :
    Nat.card (MulAction.orbitRel.Quotient δ.ker (MulAction.orbit G x)) = H.index := by
  rw [card_kernelOrbits_eq_index δ x hδ, hH]

end Feit.KernelOrbitStabilizerQuotientR3
