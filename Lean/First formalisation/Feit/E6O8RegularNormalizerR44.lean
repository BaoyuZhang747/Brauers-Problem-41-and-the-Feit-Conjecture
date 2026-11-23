import Feit.E6O8OriginalKernelCoordinatesR44

/-! The original E6 regular-Levi normalizer deduction. Lang supplies
V = N Ltilde, while the ordinary dual-centralizer argument identifies
the pair stabilizer in N. Removing the Ltilde component therefore shows
that the pair stabilizer in the FULL regular group is Ltilde.
This is the missing original deduction behind e6_proper_levi.tex:417--421;
it uses the same pair P and regular Levi, without assuming that equality.
The background Lang factor and normal-pair stabilizer are precise inputs,
as in lines 184--205 and Ruhstorfer2022 Lemma2.10/Corollary2.13. -/

noncomputable section
set_option Elab.async false
namespace Feit.E6O8RegularNormalizerR44

variable {V E : Type*} [Group V] [Group E] (rho : E →* MulAut V)
  (P : Subgroup (V ⋊[rho] E)) (N L : Subgroup V) [N.Normal]

/-- Derive the entire regular pair stabilizer from its derived subgroup
intersection and the original Lang factorization. -/
theorem regular_pair_stabilizer
    (hfactor : N ⊔ L = ⊤)
    (hLP : ∀ l ∈ L, (SemidirectProduct.inl l : V ⋊[rho] E) ∈ P)
    (hNP : ∀ n ∈ N, (SemidirectProduct.inl n : V ⋊[rho] E) ∈ P → n ∈ L) :
    P.comap (SemidirectProduct.inl : V →* V ⋊[rho] E) = L := by
  apply le_antisymm
  · intro v hv
    have hmem : v ∈ N ⊔ L := by rw [hfactor]; trivial
    obtain ⟨n, hn, l, hl, hnl⟩ := Subgroup.mem_sup_of_normal_left.mp hmem
    have hin : (SemidirectProduct.inl n : V ⋊[rho] E) ∈ P := by
      have he : (SemidirectProduct.inl n : V ⋊[rho] E) =
          SemidirectProduct.inl v * (SemidirectProduct.inl l)⁻¹ := by
        rw [← hnl, map_mul, mul_inv_cancel_right]
      rw [he]
      exact P.mul_mem hv (P.inv_mem (hLP l hl))
    rw [← hnl]
    exact L.mul_mem (hNP n hn hin) hl
  · intro l hl
    exact hLP l hl

/-- Bind the ACTUAL O8 kernel to the regular Levi, using the same
Lang factorization and pair stabilizer as the original supplement. -/
theorem original_kernel_left
    (Gamma : Subgroup E) [Gamma.Normal] (H : Subgroup (V ⋊[rho] E))
    (hHP : H ≤ P)
    (hgraph : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
    (hfactor : N ⊔ L = ⊤)
    (hLP : ∀ l ∈ L, (SemidirectProduct.inl l : V ⋊[rho] E) ∈ P)
    (hNP : ∀ n ∈ N, (SemidirectProduct.inl n : V ⋊[rho] E) ∈ P → n ∈ L)
    (b : E6O8OriginalKernelCoordinatesR44.kernel rho Gamma H) :
    (E6O8OriginalKernelCoordinatesR44.coordinates rho Gamma H b).left ∈ L := by
  apply E6O8OriginalKernelCoordinatesR44.left_mem rho Gamma H P L hHP hgraph
  intro v hv
  change v ∈ P.comap (SemidirectProduct.inl : V →* V ⋊[rho] E) at hv
  rwa [regular_pair_stabilizer rho P N L hfactor hLP hNP] at hv

end Feit.E6O8RegularNormalizerR44
