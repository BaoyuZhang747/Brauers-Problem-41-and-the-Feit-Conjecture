import Feit.OddOrthogonalSpinorTorusR34
import Feit.CyclicAutomorphismCharacters

/-! Original connected B3 Borel supplement and properness. The SAME standard
GL3 block supplies a diagonal torus inside B. An additive negative-root map,
its literal nonzero lower-triangular entry and the Borel zero-entry dictionary
supply the properness witness; its spinor value is derived in odd characteristic.
No cover, properness or all-powers stability conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalBorelGeometryR50
open Matrix OddOrthogonalSpinorTorusR34
open scoped MatrixGroups

variable {k D : Type*} [Field k] [Finite k] [Group D]
  (block : GL (Fin 3) k →* D) (theta : D →* SquareClasses k)
  (hspin : ∀ g, theta (block g) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
  (B : Subgroup D) (hTB : torus block ≤ B)

include hspin hTB in
 theorem original_borel_cover : ∀ g : D,
    ∃ s ∈ theta.ker, ∃ b ∈ B, s * b = g := by
  have htop : theta.ker ⊔ B = ⊤ := by
    apply top_unique
    rw [← kernel_torus_cover block theta hspin]
    exact sup_le_sup_left hTB theta.ker
  intro g
  apply Subgroup.mem_sup_of_normal_left.mp
  rw [htop]
  trivial

 theorem square_class_square (c : SquareClasses k) : c ^ 2 = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := kˣ) 2).range c
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩

 theorem original_odd_root_in_kernel (u : D) (p : ℕ) (hp : Odd p)
    (hpower : u ^ p = 1) : u ∈ theta.ker := by
  change theta u = 1
  obtain ⟨n, rfl⟩ := hp
  have h := congrArg theta hpower
  rw [map_pow, map_one, pow_add, pow_mul, square_class_square, one_pow,
    one_mul, pow_one] at h
  exact h

 theorem original_borel_proper (p : ℕ) [CharP k p] (hp : Odd p)
    (root : Multiplicative k →* D) (entry : D → k)
    (hBentry : ∀ b ∈ B, entry b = 0)
    (hrootentry : entry (root (Multiplicative.ofAdd (1 : k))) = 1) :
    theta.ker ⊓ B < theta.ker := by
  let u := root (Multiplicative.ofAdd (1 : k))
  have hpower : u ^ p = 1 := by
    change root (Multiplicative.ofAdd (1 : k)) ^ p = 1
    rw [← map_pow]
    have he : (Multiplicative.ofAdd (1 : k)) ^ p = 1 := by
      change Multiplicative.ofAdd (p • (1 : k)) = Multiplicative.ofAdd 0
      simp [nsmul_eq_mul, CharP.cast_eq_zero k p]
    rw [he, map_one]
  have hu : u ∈ theta.ker := original_odd_root_in_kernel theta u p hp hpower
  refine lt_of_le_of_ne inf_le_left ?_
  intro h
  have hub : u ∈ theta.ker ⊓ B := h.symm ▸ hu
  have hz := hBentry u hub.2
  have ho : entry u = 1 := hrootentry
  exact one_ne_zero (ho.symm.trans hz)

 theorem original_borel_all_field_powers [Finite D] (phi : MulAut D)
    (hB : B.map phi.toMonoidHom = B) :
    ∀ (o : Subgroup.zpowers phi) b, b ∈ B → o.val b ∈ B := by
  have hstep (b : D) (hb : b ∈ B) : phi b ∈ B := by
    rw [← hB]
    exact ⟨b, hb, rfl⟩
  have hpow : ∀ n : ℕ, ∀ b ∈ B, (phi ^ n) b ∈ B := by
    intro n
    induction n with
    | zero => intro b hb; simpa using hb
    | succ n ih =>
      intro b hb
      rw [pow_succ']
      exact hstep ((phi ^ n) b) (ih b hb)
  intro o b hb
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr o.property)
  rw [← hn]
  exact hpow n b hb

set_option pp.maxSteps 20000 in
#check original_borel_cover
set_option pp.maxSteps 20000 in
#check square_class_square
set_option pp.maxSteps 20000 in
#check original_odd_root_in_kernel
set_option pp.maxSteps 20000 in
#check original_borel_proper
set_option pp.maxSteps 20000 in
#check original_borel_all_field_powers
end Feit.B3ConnectedOriginalBorelGeometryR50
