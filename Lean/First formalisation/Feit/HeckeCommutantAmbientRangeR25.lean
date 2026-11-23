import Feit.HeckeCommutantIsotypicTransportR25

/-! The prescribed component is an actual ambient subrepresentation. Its
inclusion uses the same C and the unit corner correction; compatibility on
the whole cyclic ambient group is derived from the normal and generator laws. -/
noncomputable section
namespace Feit.HeckeCommutantAmbientRangeR25
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeCommutantIsotypicTransportR25 HeckeLocalCornerCorrectionR18

/-- A fixed linear map intertwines the whole actual cyclic ambient group
once it intertwines the normal group and the prescribed generator. -/
theorem intertwines_of_normal_generator
    {K N A B : Type*} [Semiring K] [Group N]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (psi : MulAut N) (R : Representation K (Ambient psi) A)
    (T : Representation K (Ambient psi) B) (q : A →ₗ[K] B)
    (hN : ∀ g x, q (R (SemidirectProduct.inl g) x) =
      T (SemidirectProduct.inl g) (q x))
    (hgen : ∀ x, q (R (generatorElement psi) x) = T (generatorElement psi) (q x))
    (a : Ambient psi) (x : A) : q (R a x) = T a (q x) := by
  let S : Subgroup (Ambient psi) := {
    carrier := {g | ∀ y, q (R g y) = T g (q y)}
    one_mem' := by
      intro y
      simp only [map_one, Module.End.one_apply]
    mul_mem' := by
      intro g h hg hh y
      rw [map_mul, map_mul]
      change q (R g (R h y)) = T g (T h (q y))
      rw [hg, hh]
    inv_mem' := by
      intro g hg y
      apply (T.apply_bijective g).injective
      rw [T.self_inv_apply]
      exact (hg (R g⁻¹ y)).symm.trans (congrArg q (R.self_inv_apply g y)) }
  have hn (n : normal psi) : (n : Ambient psi) ∈ S := by
    obtain ⟨g, rfl⟩ := (normalEquiv psi).surjective n
    exact hN g
  have hg : generatorElement psi ∈ S := hgen
  obtain ⟨z, hz⟩ := CyclicQuotientActionExtension.toAmbient_surjective
    (normal psi) (generatorElement psi) (generator_spans_top psi) a
  have hzmem : CyclicQuotientActionExtension.toAmbient
      (normal psi) (generatorElement psi) z ∈ S :=
    S.mul_mem (hn z.left) (S.zpow_mem hg _)
  have ha : a ∈ S := hz ▸ hzmem
  exact ha x

variable {G V H : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V) (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ f : IntertwiningMap rho rho, Commute C.val f.toLinearMap)
  (psi : MulAut G) (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1) (e : H) (he : IsIdempotentElem e)

theorem component_inl (g : G) (x : LinearMap.range (Phi e).toLinearMap) :
    (componentExtension rho Phi C hcomm psi hcov hpow e he
      (SemidirectProduct.inl g) x : V) = rho g (x : V) := by
  have h := representation_inl (K := ℂ) (V := LinearMap.range (Phi e).toLinearMap)
    psi (localRepresentation rho Phi e)
    (correction rho Phi e he C (AlgEquiv.refl : H ≃ₐ[ℂ] H)
      (identity_conjugation rho Phi C hcomm) 1 (identity_inner e he))
    (correction_covariance rho Phi e he C (AlgEquiv.refl : H ≃ₐ[ℂ] H)
      (identity_conjugation rho Phi C hcomm) 1 (identity_inner e he) psi.toMonoidHom hcov)
    (correction_pow rho Phi e he C (AlgEquiv.refl : H ≃ₐ[ℂ] H)
      (identity_conjugation rho Phi C hcomm) 1 (identity_inner e he)
      (orderOf psi) hpow (one_pow (orderOf psi))) g
  exact congrArg (fun f : Module.End ℂ (LinearMap.range (Phi e).toLinearMap) => (f x : V)) h

theorem component_generator (x : LinearMap.range (Phi e).toLinearMap) :
    (componentExtension rho Phi C hcomm psi hcov hpow e he
      (generatorElement psi) x : V) = C.val (x : V) := by
  obtain ⟨v, hv⟩ := x.property
  have hid : Phi e * Phi e = Phi e := by rw [← map_mul, he.eq]
  have ht := congrArg (fun f : IntertwiningMap rho rho => f v) hid
  change Phi e (Phi e v) = Phi e v at ht
  change Phi e v = (x : V) at hv
  have hefix : Phi e (x : V) = (x : V) := hv ▸ ht
  have hgen := representation_generator (K := ℂ) (V := LinearMap.range (Phi e).toLinearMap)
    psi (localRepresentation rho Phi e)
    (correction rho Phi e he C (AlgEquiv.refl : H ≃ₐ[ℂ] H)
      (identity_conjugation rho Phi C hcomm) 1 (identity_inner e he))
    (correction_covariance rho Phi e he C (AlgEquiv.refl : H ≃ₐ[ℂ] H)
      (identity_conjugation rho Phi C hcomm) 1 (identity_inner e he) psi.toMonoidHom hcov)
    (correction_pow rho Phi e he C (AlgEquiv.refl : H ≃ₐ[ℂ] H)
      (identity_conjugation rho Phi C hcomm) 1 (identity_inner e he)
      (orderOf psi) hpow (one_pow (orderOf psi)))
  have hv := congrArg (fun f : Module.End ℂ (LinearMap.range (Phi e).toLinearMap) => (f x : V)) hgen
  have h := correction_apply rho Phi e he C
    (AlgEquiv.refl : H ≃ₐ[ℂ] H) (identity_conjugation rho Phi C hcomm)
    1 (identity_inner e he) x
  change _ = C.val (Phi e (x : V)) at h
  exact hv.trans (h.trans (congrArg C.val hefix))

/-- The actual component subtype intertwines the entire ambient action. -/
theorem component_apply (a : Ambient psi) (x : LinearMap.range (Phi e).toLinearMap) :
    (componentExtension rho Phi C hcomm psi hcov hpow e he a x : V) =
      representation psi rho C hcov hpow a (x : V) := by
  apply intertwines_of_normal_generator psi
    (componentExtension rho Phi C hcomm psi hcov hpow e he)
    (representation psi rho C hcov hpow) (LinearMap.range (Phi e).toLinearMap).subtype
  · intro g y
    exact (component_inl rho Phi C hcomm psi hcov hpow e he g y).trans
      (LinearMap.congr_fun (representation_inl psi rho C hcov hpow g) (y : V)).symm
  · intro y
    exact (component_generator rho Phi C hcomm psi hcov hpow e he y).trans
      (LinearMap.congr_fun (representation_generator psi rho C hcov hpow) (y : V)).symm

def inclusion : IntertwiningMap
    (componentExtension rho Phi C hcomm psi hcov hpow e he)
    (representation psi rho C hcov hpow) where
  toLinearMap := (LinearMap.range (Phi e).toLinearMap).subtype
  isIntertwining' a := LinearMap.ext (component_apply rho Phi C hcomm psi hcov hpow e he a)

theorem inclusion_apply (x : LinearMap.range (Phi e).toLinearMap) :
    inclusion rho Phi C hcomm psi hcov hpow e he x = (x : V) := rfl

theorem inclusion_injective :
    Function.Injective (inclusion rho Phi C hcomm psi hcov hpow e he) :=
  Subtype.val_injective

theorem inclusion_range :
    LinearMap.range (inclusion rho Phi C hcomm psi hcov hpow e he).toLinearMap =
      LinearMap.range (Phi e).toLinearMap :=
  Submodule.range_subtype _

end Feit.HeckeCommutantAmbientRangeR25
