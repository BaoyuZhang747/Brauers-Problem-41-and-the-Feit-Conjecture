import Feit.E6O8RegularNormalizerR44

/-! The original normal-pair stabilizer argument in e6_proper_levi.tex:194--204.
The precise published inputs are compatible rational dual-normalizer quotient
transport and Lusztig-series conjugacy for the SAME selected Levi and s.
The deduction that the stabilizer lies in the Levi is proved here: adjust a
dual representative by the Levi, use FULL centralizer containment, then use
injectivity of the quotient transport. Ruhstorfer 2022 Lemma 2.10, Corollary
2.13 and proof of Lemma 4.3 supply the framework/argument pattern, not the
finished original hNP statement. Route-specific pair stability is separate.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6O8DualNormalizerR44

variable {D S : Type*} [Group D] [Group S]

/-- A dual normalizer element preserving the same rational Levi class of s
lies in that Levi, because the entire centralizer is contained there. -/
theorem dual_class_stabilizer_mem (i : D →* S) (Lstar : Subgroup D) (s : S)
    (hcentral : (Subgroup.centralizer ({s} : Set S)).comap i ≤ Lstar)
    (d : D)
    (hclass : ∃ l : Lstar, i d * s * (i d)⁻¹ = i l.val * s * (i l.val)⁻¹) :
    d ∈ Lstar := by
  obtain ⟨l, hl⟩ := hclass
  have hc : i (l.val⁻¹ * d) * s * (i (l.val⁻¹ * d))⁻¹ = s := by
    calc
      _ = (i l.val)⁻¹ * (i d * s * (i d)⁻¹) * i l.val := by
        simp only [map_mul, map_inv]
        group
      _ = (i l.val)⁻¹ * (i l.val * s * (i l.val)⁻¹) * i l.val := by rw [hl]
      _ = s := by group
  have hcomm : i (l.val⁻¹ * d) * s = s * i (l.val⁻¹ * d) := by
    exact (mul_inv_eq_iff_eq_mul).mp hc
  have hld : l.val⁻¹ * d ∈ Lstar :=
    hcentral (Subgroup.mem_centralizer_singleton_iff.mpr hcomm)
  have hm := Lstar.mul_mem l.property hld
  simpa only [mul_inv_cancel_left] using hm

variable {V E Q Qstar : Type*} [Group V] [Group E] [Group Q] [Group Qstar]
  (rho : E →* MulAut V) (P : Subgroup (V ⋊[rho] E)) (N L : Subgroup V)

/-- The actual normal subgroup's pair stabilizer, with no chosen section. -/
abbrev normalPair : Subgroup V :=
  N ⊓ P.comap (SemidirectProduct.inl : V →* V ⋊[rho] E)

/-- Compatible rational duality is used only on the literal normal-pair
stabilizer. Its injectivity kills the primal quotient after the original
dual-class adjustment, rather than assuming the desired primal membership. -/
theorem normal_pair_le
    (q : normalPair rho P N →* Q)
    (hq : q.ker = L.comap (normalPair rho P N).subtype)
    (i : D →* S) (Lstar : Subgroup D) (s : S)
    (qstar : D →* Qstar) (hqstar : qstar.ker = Lstar)
    (dual : Q →* Qstar) (hfaithful : Function.Injective dual)
    (hcentral : (Subgroup.centralizer ({s} : Set S)).comap i ≤ Lstar)
    (htransport : ∀ n : normalPair rho P N, ∃ d : D,
      dual (q n) = qstar d ∧
        ∃ l : Lstar, i d * s * (i d)⁻¹ = i l.val * s * (i l.val)⁻¹) :
    ∀ n ∈ N, (SemidirectProduct.inl n : V ⋊[rho] E) ∈ P → n ∈ L := by
  intro n hn hp
  let b : normalPair rho P N := ⟨n, hn, hp⟩
  obtain ⟨d, hd, hclass⟩ := htransport b
  have hdl : d ∈ Lstar := dual_class_stabilizer_mem i Lstar s hcentral d hclass
  have hqd : qstar d = 1 := by
    apply MonoidHom.mem_ker.mp
    rwa [hqstar]
  have hqn : q b = 1 := hfaithful (by rw [hd, hqd, map_one])
  have hb : b ∈ q.ker := MonoidHom.mem_ker.mpr hqn
  rw [hq] at hb
  exact hb

/-- Bind that original duality argument, Lang factorization, and graph
removal to EVERY element of the actual O8 kernel. The graph word belongs
only to the larger pair stabilizer P, not necessarily the chi stabilizer. -/
theorem original_kernel_left [N.Normal]
    (Gamma : Subgroup E) [Gamma.Normal] (H : Subgroup (V ⋊[rho] E))
    (hHP : H ≤ P)
    (hgraph : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
    (hfactor : N ⊔ L = ⊤)
    (hLP : ∀ l ∈ L, (SemidirectProduct.inl l : V ⋊[rho] E) ∈ P)
    (q : normalPair rho P N →* Q)
    (hq : q.ker = L.comap (normalPair rho P N).subtype)
    (i : D →* S) (Lstar : Subgroup D) (s : S)
    (qstar : D →* Qstar) (hqstar : qstar.ker = Lstar)
    (dual : Q →* Qstar) (hfaithful : Function.Injective dual)
    (hcentral : (Subgroup.centralizer ({s} : Set S)).comap i ≤ Lstar)
    (htransport : ∀ n : normalPair rho P N, ∃ d : D,
      dual (q n) = qstar d ∧
        ∃ l : Lstar, i d * s * (i d)⁻¹ = i l.val * s * (i l.val)⁻¹)
    (b : E6O8OriginalKernelCoordinatesR44.kernel rho Gamma H) :
    (E6O8OriginalKernelCoordinatesR44.coordinates rho Gamma H b).left ∈ L :=
  E6O8RegularNormalizerR44.original_kernel_left rho P N L Gamma H hHP hgraph
    hfactor hLP (normal_pair_le rho P N L q hq i Lstar s qstar hqstar
      dual hfaithful hcentral htransport) b

end Feit.E6O8DualNormalizerR44
