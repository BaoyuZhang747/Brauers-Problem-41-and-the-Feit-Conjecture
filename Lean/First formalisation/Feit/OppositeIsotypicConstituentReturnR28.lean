import Feit.CommutantIsotypicExtensionR25

/-! A bounded final-assembly adapter for the original opposite construction.
The input whole-component extension is the one already derived from the SAME
raw opposition scalar. Its generator centrality and source response descend
through the literal character projector. Existing constituent machinery then
chooses one irreducible extension before every coefficient response. No norm,
commutation, decomposition or character theorem is cited as a new input here;
the ordinary theorem arguments are results of the preceding original joins. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OppositeIsotypicConstituentReturnR28
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

variable {G V U : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (rho : Representation ℂ G V) (tau : Representation ℂ G U) [IsIrreducible tau]

local notation "p" => IsotypicCharacterProjectorR2.intertwiner tau rho
local notation "VR" => LinearMap.range (IsotypicCharacterProjectorR2.operator tau rho)
local notation "RR" => (Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (IsotypicCharacterProjectorR2.intertwiner tau rho)) :
    Representation ℂ G VR)

private theorem projector_idempotent
    (hocc : Feit.characterInnerProduct rho.character tau.character ≠ 0) :
    IsIdempotentElem (p) := by
  have ho : Feit.characterInnerProduct tau.character rho.character ≠ 0 := by
    rwa [Feit.characterInnerProduct_comm]
  let Phi := AlgEquiv.symm (IntertwiningMap.equivAlgEnd rho)
  obtain ⟨e, he, _, hp, _, _⟩ :=
    HeckeIsotypicSimpleCornerR25.exists_simple_corner_of_pairing rho Phi tau ho
  exact hp ▸ RepresentationIdempotentCornerR2.mapped_idempotent Phi.toRingEquiv e he

private theorem range_occurrence
    (hocc : Feit.characterInnerProduct rho.character tau.character ≠ 0) :
    Feit.characterInnerProduct (RR).character tau.character ≠ 0 := by
  have ho : Feit.characterInnerProduct tau.character rho.character ≠ 0 := by
    rwa [Feit.characterInnerProduct_comm]
  obtain ⟨f, hf⟩ := (Feit.characterInnerProduct_ne_zero_iff_nonzero_intertwiner tau rho).mp ho
  have hsupport (x : U) : (p) (f x) = f x := by
    have hn := IsotypicCharacterProjectorR2.operator_natural tau tau rho f
    have ht : IsotypicCharacterProjectorR2.operator tau tau = 1 := by
      rw [IsotypicCharacterProjectorR2.operator_on_irreducible,
        if_pos ⟨Representation.Equiv.refl tau⟩]
    rw [ht] at hn
    exact LinearMap.congr_fun hn x
  let fR : IntertwiningMap tau (RR) :=
    { toLinearMap := f.toLinearMap.codRestrict (p).range.toSubmodule
        (fun x => ⟨f x, hsupport x⟩)
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact LinearMap.congr_fun (f.isIntertwining' g) x }
  have hfR : fR ≠ 0 := by
    intro hz
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun y : VR => (y : V)) (congrArg (fun a => a x) hz)
  have hoR := (Feit.characterInnerProduct_ne_zero_iff_nonzero_intertwiner tau (RR)).mpr ⟨fR, hfR⟩
  rwa [Feit.characterInnerProduct_comm] at hoR

private theorem restricted_commutes
    (Q : Module.End ℂ V) (hQ : ∀ a : IntertwiningMap rho rho, Commute Q a.toLinearMap)
    (hp : IsIdempotentElem (p)) (C : (Module.End ℂ VR)ˣ)
    (hC : ∀ x : VR, (C.val x).val = Q x.val)
    (f : IntertwiningMap (RR) (RR)) : Commute C.val f.toLinearMap := by
  let inc : IntertwiningMap (RR) rho :=
    { toLinearMap := (p).range.toSubmodule.subtype
      isIntertwining' _ := rfl }
  let ret : IntertwiningMap rho (RR) :=
    { toLinearMap := (p).toLinearMap.rangeRestrict
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact IntertwiningMap.isIntertwining rho rho (p) g x }
  have hretract (x : VR) : ret x.val = x := by
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change (p) x.val = x.val
    change (p) y = x.val at hy
    rw [← hy]
    exact congrArg (fun a : IntertwiningMap rho rho => a y) hp
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hc := LinearMap.congr_fun (hQ (inc.comp (f.comp ret))).eq x.val
  change Q (f (ret x.val)).val = (f (ret (Q x.val))).val at hc
  rw [hretract x, ← hC x, hretract (C.val x)] at hc
  exact (hC (f x)).trans hc

private theorem projector_response (sigma : ℂ ≃+* ℂ)
    (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hchar : ∀ g, sigma (tau.character g) = tau.character g) (x : V) :
    S ((p) x) = (p) (S x) := by
  change S (IsotypicCharacterProjectorR2.operator tau rho x) =
    IsotypicCharacterProjectorR2.operator tau rho (S x)
  have hscale (c : ℂ) (z : V) : S (c • z) = sigma c • S z := map_smulₛₗ S c z
  have hsum (f : G → V) : S (∑ g, f g) = ∑ g, S (f g) := map_sum S f Finset.univ
  simp only [IsotypicCharacterProjectorR2.operator, LinearMap.smul_apply,
    LinearMap.sum_apply, hscale, hsum, map_div₀, map_natCast, hchar, hSrho]

private theorem generator_period (phi : MulAut G) :
    generatorElement phi ^ orderOf phi = 1 := by
  change (SemidirectProduct.inr (generatorAut phi) : Ambient phi) ^ orderOf phi = 1
  rw [← map_pow]
  have h : generatorAut phi ^ orderOf phi = 1 := by
    apply Subtype.ext
    exact pow_orderOf_eq_one phi
  rw [h, map_one]

set_option Elab.async false

/-- The preselected whole-isotypic extension determines one irreducible
extension before every response. All source responses use the identical
quotient character; no fixed primitive idempotent is assumed. -/
theorem exists_constituent_return
    (K0 : Module.End ℂ V)
    (hcomm : ∀ a : IntertwiningMap rho rho, Commute K0 a.toLinearMap)
    (s : ℚ) (phi : MulAut G)
    (Ewhole : Representation ℂ (Ambient phi) VR)
    (hInl : ∀ g, Ewhole (SemidirectProduct.inl g) = (RR) g)
    (hGen : ∀ x : VR, (Ewhole (generatorElement phi) x).val = (s : ℂ)⁻¹ • K0 x.val)
    (hocc : Feit.characterInnerProduct rho.character tau.character ≠ 0) :
    ∃ E : Representation ℂ (Ambient phi) U,
      IsIrreducible E ∧ (∀ g, E (SemidirectProduct.inl g) = tau g) ∧
      ∀ (sigma : ℂ ≃+* ℂ) (S : V ≃ₛₗ[sigma.toRingHom] V),
        (∀ g x, S (rho g x) = rho g (S x)) →
      ∀ nu : Ambient phi ⧸ normal phi →* ℂˣ,
        (∀ x, S (K0 x) = (nu (generator phi) : ℂ) • K0 (S x)) →
        (∀ g, sigma (tau.character g) = tau.character g) →
      ∃ T : U ≃ₛₗ[sigma.toRingHom] U,
        (∀ a x, T (E a x) = (nu (QuotientGroup.mk' (normal phi) a) : ℂ) • E a (T x)) ∧
        ∀ a, sigma (E.character a) =
          (nu (QuotientGroup.mk' (normal phi) a) : ℂ) * E.character a := by
  let C : (Module.End ℂ VR)ˣ := Ewhole.asGroupHom (generatorElement phi)
  have hCv : C.val = Ewhole (generatorElement phi) := Ewhole.asGroupHom_apply _
  have hCi : C.inv = Ewhole ((generatorElement phi)⁻¹) := by
    change (C⁻¹).val = _
    rw [← map_inv]
    exact Ewhole.asGroupHom_apply _
  let Q : Module.End ℂ V := (s : ℂ)⁻¹ • K0
  have hQ (a : IntertwiningMap rho rho) : Commute Q a.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (s : ℂ)⁻¹ • K0 (a x) = a ((s : ℂ)⁻¹ • K0 x)
    rw [map_smul]
    exact congrArg (fun y : V => (s : ℂ)⁻¹ • y) (LinearMap.congr_fun (hcomm a).eq x)
  have hC (x : VR) : (C.val x).val = Q x.val := by rw [hCv]; exact hGen x
  have hcentral : ∀ a : IntertwiningMap (RR) (RR), Commute C.val a.toLinearMap :=
    restricted_commutes rho tau Q hQ (projector_idempotent rho tau hocc) C hC
  have hcov (g : G) : C.val * Ewhole (SemidirectProduct.inl g) * C.inv =
      Ewhole (SemidirectProduct.inl (phi g)) := by
    rw [hCv, hCi, ← map_mul, ← map_mul]
    have hg := congrArg (fun n : normal phi => (n : Ambient phi))
      (conjugation_generator phi g)
    change generatorElement phi * SemidirectProduct.inl g *
      (generatorElement phi)⁻¹ = SemidirectProduct.inl (phi g) at hg
    rw [hg]
  have hperiod : C ^ orderOf phi = 1 := by
    change Ewhole.asGroupHom (generatorElement phi) ^ orderOf phi = 1
    rw [← map_pow, generator_period, map_one]
  obtain ⟨e, he, hs, hp, pi, hpi, t, hIrr, hN, hGenerator, hMultiple, hReturn⟩ :=
    CommutantIsotypicExtensionR25.exists_constituent_extension
      (RR) C hcentral phi (fun g => by simpa only [hInl] using! hcov g)
      hperiod tau (range_occurrence rho tau hocc)
  refine ⟨_, hIrr, hN, ?_⟩
  intro sigma S hSrho nu hSK hchar
  letI : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
  letI : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma
  have hE (x : V) : (p) (S x) = S ((p) x) := (projector_response rho tau sigma S hSrho hchar x).symm
  let SR : VR ≃ₛₗ[sigma.toRingHom] VR :=
    SemilinearRangeRestrictionR2.restrictEquiv (p).toLinearMap sigma S hE
  have hSR (g : G) (x : VR) : SR ((RR) g x) = (RR) g (SR x) := by
    apply Subtype.ext
    exact hSrho g x.val
  have hSC (x : VR) : SR (C.val x) = (nu (generator phi) : ℂ) • C.val (SR x) := by
    apply Subtype.ext
    change S (C.val x).val = (nu (generator phi) : ℂ) • (C.val (SR x)).val
    rw [hC, hC]
    change S ((s : ℂ)⁻¹ • K0 x.val) =
      (nu (generator phi) : ℂ) • ((s : ℂ)⁻¹ • K0 (S x.val))
    have hr : sigma ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by rw [map_inv₀, map_ratCast]
    calc
      _ = sigma ((s : ℂ)⁻¹) • S (K0 x.val) := map_smulₛₗ S _ _
      _ = (s : ℂ)⁻¹ • ((nu (generator phi) : ℂ) • K0 (S x.val)) := by rw [hr, hSK]
      _ = _ := smul_comm _ _ _
  exact hReturn sigma SR hSR nu hSC hchar

#check exists_constituent_return

end Feit.OppositeIsotypicConstituentReturnR28
