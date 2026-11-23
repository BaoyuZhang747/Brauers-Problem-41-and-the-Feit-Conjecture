import Feit.E6OriginalCarrierGeometryR38

/-! EZ6 uses the SAME Lang witness in the original algebraic group.
Only points fixed by both prime Frobenius to the f-th power and graph
are populated in the finite group. This follows from the actual split
or graph-twisted fixed-locus dictionary; neither finite group is replaced
by the other. The actual right coordinate phi^f is never discarded. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroLangGeometryR55

/-- One witness constructs the conjugate and lift together. In the split
application phi^f=1; in the twisted application phi^f=gamma. The raw
common-fixed-point inclusion is a consequence of the actual fixed-locus
dictionary in either case, not an existence assertion for the carrier. -/
theorem exists_same_witness
    {N X Q : Type*} [Group N] [Group X] [Group Q]
    (F tau : X →* X) (action : Q →* MulAut N)
    (i : N →* X) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma)
    (f : ℕ)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0) (hta : tau (i a0) = i a0)
    (k : ℕ) (b : X)
    (hLang : b⁻¹ * F^[f] b = (i (a0 ^ k))⁻¹)
    (htb : tau b = b) (htF : ∀ x, tau (F x) = F (tau x)) :
    ∃ a g : N,
      i a = b * i a0 * b⁻¹ ∧
      i g = LangNormCarrier.lift F b ∧
      orderOf a = orderOf a0 ∧
      action gamma a = a ∧
      action gamma g = g ∧
      let h : N ⋊[action] Q := ⟨g,phi⟩
      h ^ f = SemidirectProduct.inl (a ^ k) * SemidirectProduct.inr (phi ^ f) ∧
      Commute h (SemidirectProduct.inl a) ∧
      Commute h (SemidirectProduct.inr gamma) := by
  have hFn : F (i (a0 ^ k)) = i (a0 ^ k) := by rw [map_pow,map_pow,hFa]
  have hna : Commute (i (a0 ^ k)) (i a0) := by
    rw [map_pow]
    exact (Commute.refl (i a0)).pow_left k
  have hat : tau (b * i a0 * b⁻¹) = b * i a0 * b⁻¹ := by
    simp only [map_mul,map_inv,htb,hta]
  have hgt : tau (LangNormCarrier.lift F b) = LangNormCarrier.lift F b := by
    simp only [LangNormCarrier.lift,map_mul,map_inv,htb,htF,htb]
  obtain ⟨a,ha⟩ := hfixed (b * i a0 * b⁻¹)
    (LangNormCarrier.conjugate_fixed F f b (i (a0 ^ k)) hLang (i a0) hFa hna) hat
  obtain ⟨g,hg⟩ := hfixed (LangNormCarrier.lift F b)
    (LangNormCarrier.lift_fixed F f b (i (a0 ^ k)) hLang hFn) hgt
  have hao : orderOf a = orderOf a0 := by
    calc
      orderOf a = orderOf (i a) := (orderOf_injective i hi a).symm
      _ = orderOf (MulAut.conj b (i a0)) := congrArg orderOf ha
      _ = orderOf (i a0) := orderOf_injective (MulAut.conj b).toMonoidHom
        (MulAut.conj b).injective (i a0)
      _ = orderOf a0 := orderOf_injective i hi a0
  have hga : action gamma a = a := by
    apply hi
    rw [hgraph,ha]
    exact hat
  have hgg : action gamma g = g := by
    apply hi
    rw [hgraph,hg]
    exact hgt
  have hap : i (a ^ k) = b * i (a0 ^ k) * b⁻¹ := by
    calc
      i (a ^ k) = (i a) ^ k := map_pow i a k
      _ = (MulAut.conj b (i a0)) ^ k := congrArg (fun x => x ^ k) ha
      _ = MulAut.conj b (i (a0 ^ k)) := by rw [map_pow,map_pow]
      _ = b * i (a0 ^ k) * b⁻¹ := rfl
  refine ⟨a,g,ha,hg,hao,hga,hgg,?_,?_,?_⟩
  · exact E6OriginalCarrierGeometryR38.power F action i hi phi hcompat
      f b (i (a0 ^ k)) hLang g (a ^ k) hg hap
  · exact E6OriginalCarrierGeometryR38.commutes_conjugated F action i hi phi
      hcompat b (i a0) hFa g a hg ha
  · exact E6OriginalCarrierGeometryR38.commutes_outer action g phi gamma houter hgg

end Feit.E6ZeroLangGeometryR55
