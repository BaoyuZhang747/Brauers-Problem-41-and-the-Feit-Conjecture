import Feit.E6ZeroAmbientCyclicLineR55

/-! Concrete neutral E6 callers: construct the literal odd-characteristic
generator and prescribed line, or the characteristic-two product of orders
eight and three, before applying the SAME upper-selected phase and B-Lang
construction. Carry that SAME line into the actual semidirect ambient.
No a0, order, lambda0, phase or lower-field outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroRawNeutralUpperLangR55
open scoped MatrixGroups

/-- Odd characteristic data and split SAME-upper return: one literal line. -/
theorem odd_split_from_raw
    {K L N Z Q : Type*} [Field K] [Field L] [Finite K] [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m p : ℕ) [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (theta : Irr D) (upper : CharacterExtensions D theta)
    (htheta : theta.field ≤ cyclotomicField (24 * p))
    (hA : BrauerRealisationInput (N ⋊[action] Q))
    (M : Subgroup (N ⋊[action] Q))
    (hkill : ∀ x : M,
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (x : N ⋊[action] Q)) = 1)
    (hpower : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (2 ^ e) ∈ M)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x)) :
    ∃ d : Kˣ, orderOf d = 24 ∧ ∃ a0 : N,
      a0 = j (E6CyclicSubgroupR38.diagonalHom d,
        SL2BruhatCoordinatesR19.upper (1 : L)) ∧
      orderOf a0 = 24 * p ∧ ∃ lambda0 : Subgroup.zpowers a0 →* ℂˣ,
      lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField (24 * p) ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (SemidirectProduct.inr phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ (p * (m * s.val))))⁻¹ ∧
      ∃ a g : N,
        i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf a0 ∧ action gamma a = a ∧ action gamma g = g ∧
        (let h : N ⋊[action] Q := ⟨g,phi⟩
         h ^ f = SemidirectProduct.inl ((a ^ p) ^ (m * s.val)) *
           SemidirectProduct.inr (phi ^ f) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr gamma)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ p) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
            i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ p) ^ (m * s.val)) := by
  obtain ⟨d,hd,a0,ha,haB,hFa,_hga,ho,lambda0,hvalue0,hfield0⟩ :=
    E6ZeroNeutralCyclicR55.odd_generator_line p hp hk hp5 hK
      i F tau B hgraphB j hker hjB hFj
  refine ⟨d,hd,a0,ha,ho,lambda0,hvalue0,hfield0,?_⟩
  obtain ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues⟩ :=
    E6ZeroNeutralUpperLangR55.split_from_upper_return
      F tau action i hi phi gamma hcompat hgraph houter f e m p
      hf hk hcop D theta upper htheta hA M
      hkill hpower
      hfixed B hgraphB hLangB htF a0 haB hFa ho lambda0 hvalue0
  refine ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues,?_,?_⟩
  · exact (E6ZeroAmbientCyclicLineR55.line_field action a lambda).trans hfield
  · exact hphase.trans (E6ZeroAmbientCyclicLineR55.line_power_value
      action a lambda p (m * s.val)).symm

/-- Odd characteristic data and twisted SAME-upper return: one literal line. -/
theorem odd_twisted_from_raw
    {K L N Z Q : Type*} [Field K] [Field L] [Finite K] [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m p : ℕ) [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (theta : Irr D) (upper : CharacterExtensions D theta)
    (htheta : theta.field ≤ cyclotomicField (24 * p))
    (hA : BrauerRealisationInput (N ⋊[action] Q))
    (M : Subgroup (N ⋊[action] Q))
    (hkill : ∀ x : M,
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (x : N ⋊[action] Q)) = 1)
    (hm : Odd m)
    (hpower : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ f = SemidirectProduct.inr gamma)
    (hgraphReturn :
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (SemidirectProduct.inr gamma)) = 1)
    (hmiddle : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (2 * 2 ^ e) ∈ M)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x)) :
    ∃ d : Kˣ, orderOf d = 24 ∧ ∃ a0 : N,
      a0 = j (E6CyclicSubgroupR38.diagonalHom d,
        SL2BruhatCoordinatesR19.upper (1 : L)) ∧
      orderOf a0 = 24 * p ∧ ∃ lambda0 : Subgroup.zpowers a0 →* ℂˣ,
      lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField (24 * p) ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' D (SemidirectProduct.inr phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ (p * (m * s.val))))⁻¹ ∧
      ∃ a g : N,
        i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf a0 ∧ action gamma a = a ∧ action gamma g = g ∧
        (let h : N ⋊[action] Q := ⟨g,phi⟩
         h ^ f = SemidirectProduct.inl ((a ^ p) ^ (m * s.val)) *
           SemidirectProduct.inr (phi ^ f) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr gamma)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ p) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
            i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ p) ^ (m * s.val)) := by
  obtain ⟨d,hd,a0,ha,haB,hFa,_hga,ho,lambda0,hvalue0,hfield0⟩ :=
    E6ZeroNeutralCyclicR55.odd_generator_line p hp hk hp5 hK
      i F tau B hgraphB j hker hjB hFj
  refine ⟨d,hd,a0,ha,ho,lambda0,hvalue0,hfield0,?_⟩
  obtain ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues⟩ :=
    E6ZeroNeutralUpperLangR55.twisted_from_upper_return
      F tau action i hi phi gamma hcompat hgraph houter f e m p
      hf hk hcop D theta upper htheta hA M
      hkill hm hpower hgraphReturn hmiddle
      hfixed B hgraphB hLangB htF a0 haB hFa ho lambda0 hvalue0
  refine ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues,?_,?_⟩
  · exact (E6ZeroAmbientCyclicLineR55.line_field action a lambda).trans hfield
  · exact hphase.trans (E6ZeroAmbientCyclicLineR55.line_power_value
      action a lambda p (m * s.val)).symm

/-- Characteristic-two data and split SAME-upper return: one literal line. -/
theorem two_split_from_raw
    {N Z Q : Type*} [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m : ℕ)
    (hf : f = m * 2 ^ e)
    (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (theta : Irr D) (upper : CharacterExtensions D theta)
    (htheta : theta.field ≤ cyclotomicField (24 * 1))
    (hA : BrauerRealisationInput (N ⋊[action] Q))
    (M : Subgroup (N ⋊[action] Q))
    (hkill : ∀ x : M,
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' D (x : N ⋊[action] Q)) = 1)
    (hpower : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (2 ^ e) ∈ M)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t) :
    orderOf (u * t) = 24 ∧ ∃ lambda0 : Subgroup.zpowers (u * t) →* ℂˣ,
      lambda0 ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ = CyclicComplexPairingR3.complexRoot 24 ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField 24 ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' D (SemidirectProduct.inr phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1)).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i ((u * t) ^ (1 * (m * s.val))))⁻¹ ∧
      ∃ a g : N,
        i a = b * i (u * t) * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf (u * t) ∧ action gamma a = a ∧ action gamma g = g ∧
        (let h : N ⋊[action] Q := ⟨g,phi⟩
         h ^ f = SemidirectProduct.inl ((a ^ 1) ^ (m * s.val)) *
           SemidirectProduct.inr (phi ^ f) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr gamma)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * 1) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ 1) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers (u * t)) (x : Subgroup.zpowers a),
            i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ 1) ^ (m * s.val)) := by
  obtain ⟨haB,hFa,_hga,ho,lambda0,hvalue0,hfield0⟩ :=
    E6ZeroNeutralCyclicR55.two_generator_line i F tau B hgraphB
      u t hu ht hcomm huB htB hFu hFt
  refine ⟨ho,lambda0,hvalue0,hfield0,?_⟩
  obtain ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues⟩ :=
    E6ZeroNeutralUpperLangR55.split_from_upper_return
      F tau action i hi phi gamma hcompat hgraph houter f e m 1
      hf (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1) D theta upper htheta hA M
      hkill hpower
      hfixed B hgraphB hLangB htF (u * t) haB hFa ho lambda0 hvalue0
  refine ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues,?_,?_⟩
  · exact (E6ZeroAmbientCyclicLineR55.line_field action a lambda).trans hfield
  · exact hphase.trans (E6ZeroAmbientCyclicLineR55.line_power_value
      action a lambda 1 (m * s.val)).symm

/-- Characteristic-two data and twisted SAME-upper return: one literal line. -/
theorem two_twisted_from_raw
    {N Z Q : Type*} [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m : ℕ)
    (hf : f = m * 2 ^ e)
    (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (theta : Irr D) (upper : CharacterExtensions D theta)
    (htheta : theta.field ≤ cyclotomicField (24 * 1))
    (hA : BrauerRealisationInput (N ⋊[action] Q))
    (M : Subgroup (N ⋊[action] Q))
    (hkill : ∀ x : M,
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' D (x : N ⋊[action] Q)) = 1)
    (hm : Odd m)
    (hpower : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ f = SemidirectProduct.inr gamma)
    (hgraphReturn :
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' D (SemidirectProduct.inr gamma)) = 1)
    (hmiddle : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ (2 * 2 ^ e) ∈ M)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t) :
    orderOf (u * t) = 24 ∧ ∃ lambda0 : Subgroup.zpowers (u * t) →* ℂˣ,
      lambda0 ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ = CyclicComplexPairingR3.complexRoot 24 ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField 24 ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine D theta upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        htheta hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' D (SemidirectProduct.inr phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1)).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i ((u * t) ^ (1 * (m * s.val))))⁻¹ ∧
      ∃ a g : N,
        i a = b * i (u * t) * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf (u * t) ∧ action gamma a = a ∧ action gamma g = g ∧
        (let h : N ⋊[action] Q := ⟨g,phi⟩
         h ^ f = SemidirectProduct.inl ((a ^ 1) ^ (m * s.val)) *
           SemidirectProduct.inr (phi ^ f) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr gamma)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * 1) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ 1) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers (u * t)) (x : Subgroup.zpowers a),
            i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ 1) ^ (m * s.val)) := by
  obtain ⟨haB,hFa,_hga,ho,lambda0,hvalue0,hfield0⟩ :=
    E6ZeroNeutralCyclicR55.two_generator_line i F tau B hgraphB
      u t hu ht hcomm huB htB hFu hFt
  refine ⟨ho,lambda0,hvalue0,hfield0,?_⟩
  obtain ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues⟩ :=
    E6ZeroNeutralUpperLangR55.twisted_from_upper_return
      F tau action i hi phi gamma hcompat hgraph houter f e m 1
      hf (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1) D theta upper htheta hA M
      hkill hm hpower hgraphReturn hmiddle
      hfixed B hgraphB hLangB htF (u * t) haB hFa ho lambda0 hvalue0
  refine ⟨s,hs,b,hb,hLang,a,g,ha,hg,horder,hga,hgg,hgeom,lambda,hvalue,hfield,hphase,hvalues,?_,?_⟩
  · exact (E6ZeroAmbientCyclicLineR55.line_field action a lambda).trans hfield
  · exact hphase.trans (E6ZeroAmbientCyclicLineR55.line_power_value
      action a lambda 1 (m * s.val)).symm

end Feit.E6ZeroRawNeutralUpperLangR55
