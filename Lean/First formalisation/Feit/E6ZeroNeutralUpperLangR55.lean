import Feit.E6ZeroGeneratorPhaseR54
import Feit.E6ZeroNeutralCyclicR55
import Feit.E6ZeroNeutralPhaseCallersR55

/-! Select the canonical phase from the SAME upper character first.
The selected index then determines the inverse-power Lang target in the
SAME graph-fixed B. The original cyclic line is transported, never selected
again. Actual finite-group/fixed-locus/Delta/cover geometry remains internal.
The parameter kappa is 1 in characteristic two and p in odd characteristic. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralUpperLangR55

private instance finiteSemidirect {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (action : H →* MulAut G) : Finite (G ⋊[action] H) :=
  Finite.of_equiv (G × H) SemidirectProduct.equivProd.symm

/-- Split case: the actual odd-middle power/return of the SAME upper
selects s; the Lang power kappa*m*s is chosen only after that selection. -/
theorem split_from_upper_return
    {N Z Q : Type*} [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m kappa : ℕ) [NeZero kappa]
    (hf : f = m * 2 ^ e) (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (theta : Irr D) (upper : CharacterExtensions D theta)
    (htheta : theta.field ≤ cyclotomicField (24 * kappa))
    (hA : BrauerRealisationInput (N ⋊[action] Q))
    (M : Subgroup (N ⋊[action] Q))
    (hkill : ∀ x : M,
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * kappa))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (x : N ⋊[action] Q)) = 1)
    (hpower : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (2 ^ e) ∈ M)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (a0 : N) (haB : i a0 ∈ B) (hFa : F (i a0) = i a0)
    (horder : orderOf a0 = 24 * kappa)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa)) :
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * kappa))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (SemidirectProduct.inr phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ (kappa * (m * s.val))))⁻¹ ∧
      ∃ a g : N,
        i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf a0 ∧ action gamma a = a ∧ action gamma g = g ∧
        (let h : N ⋊[action] Q := ⟨g,phi⟩
         h ^ f = SemidirectProduct.inl ((a ^ kappa) ^ (m * s.val)) *
           SemidirectProduct.inr (phi ^ f) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr gamma)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * kappa) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * kappa) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ kappa) ^ (m * s.val)) ∧
          ∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
            i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0 := by
  obtain ⟨s,hs⟩ := E6ZeroGeneratorPhaseR54.split_phase e
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ e))
    (by decide : 4 ∣ 24) hk hcop D theta upper htheta hA M
    (SemidirectProduct.inr phi) hkill hpower
  obtain ⟨b,hb,hLang,a,g,ha,hg,horder',hga,hgg,hgeom,lambda,hvalue,hfield,hvalues⟩ :=
    E6ZeroNeutralCyclicR55.same_B_lang_line F tau action i hi phi gamma hcompat
      hgraph houter f hfixed B hgraphB hLangB htF a0 haB hFa
      (kappa * (m * s.val)) (24 * kappa)
      (Nat.mul_pos (by decide) (NeZero.pos kappa)) horder lambda0 hvalue0
  refine ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder',hga,hgg,?_,lambda,hvalue,hfield,?_,hvalues⟩
  · refine ⟨?_,hgeom.2⟩
    simpa only [pow_mul] using hgeom.1
  · exact E6ZeroNeutralPhaseCallersR55.standardPhase_power
      ⟨a, Subgroup.mem_zpowers a⟩ lambda e m kappa f s hf hvalue

/-- Twisted case: the literal field/graph relation and the SAME
upper's odd-middle/graph return select s before the identical Lang step. -/
theorem twisted_from_upper_return
    {N Z Q : Type*} [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m kappa : ℕ) [NeZero kappa]
    (hf : f = m * 2 ^ e) (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (theta : Irr D) (upper : CharacterExtensions D theta)
    (htheta : theta.field ≤ cyclotomicField (24 * kappa))
    (hA : BrauerRealisationInput (N ⋊[action] Q))
    (M : Subgroup (N ⋊[action] Q))
    (hkill : ∀ x : M,
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * kappa))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (x : N ⋊[action] Q)) = 1)
    (hm : Odd m)
    (hpower : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ f = SemidirectProduct.inr gamma)
    (hgraphReturn :
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * kappa))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (SemidirectProduct.inr gamma)) = 1)
    (hmiddle : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (2 * 2 ^ e) ∈ M)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (a0 : N) (haB : i a0 ∈ B) (hFa : F (i a0) = i a0)
    (horder : orderOf a0 = 24 * kappa)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa)) :
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * kappa))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (SemidirectProduct.inr phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ (kappa * (m * s.val))))⁻¹ ∧
      ∃ a g : N,
        i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf a0 ∧ action gamma a = a ∧ action gamma g = g ∧
        (let h : N ⋊[action] Q := ⟨g,phi⟩
         h ^ f = SemidirectProduct.inl ((a ^ kappa) ^ (m * s.val)) *
           SemidirectProduct.inr (phi ^ f) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr gamma)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * kappa) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * kappa) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ kappa) ^ (m * s.val)) ∧
          ∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
            i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0 := by
  have hp : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (m * 2 ^ e) =
      SemidirectProduct.inr gamma := by simpa only [hf] using hpower
  obtain ⟨s,hs⟩ := E6ZeroGeneratorPhaseR54.twisted_phase e
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ e))
    (by decide : 4 ∣ 24) hk hcop D theta upper htheta hA M
    (SemidirectProduct.inr phi) (SemidirectProduct.inr gamma) m hm
    hkill hp hgraphReturn hmiddle
  obtain ⟨b,hb,hLang,a,g,ha,hg,horder',hga,hgg,hgeom,lambda,hvalue,hfield,hvalues⟩ :=
    E6ZeroNeutralCyclicR55.same_B_lang_line F tau action i hi phi gamma hcompat
      hgraph houter f hfixed B hgraphB hLangB htF a0 haB hFa
      (kappa * (m * s.val)) (24 * kappa)
      (Nat.mul_pos (by decide) (NeZero.pos kappa)) horder lambda0 hvalue0
  refine ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder',hga,hgg,?_,lambda,hvalue,hfield,?_,hvalues⟩
  · refine ⟨?_,hgeom.2⟩
    simpa only [pow_mul] using hgeom.1
  · exact E6ZeroNeutralPhaseCallersR55.standardPhase_power
      ⟨a, Subgroup.mem_zpowers a⟩ lambda e m kappa f s hf hvalue

end Feit.E6ZeroNeutralUpperLangR55
