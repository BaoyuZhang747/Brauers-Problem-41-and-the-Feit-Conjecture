import Feit.E6ZeroRawNeutralUpperLangR55
import Feit.E6ZeroOuterCoordinatePeriodsR55

/-! The original neutral E6 Lang lift in literal pinned outer coordinates.
The SAME raw constructor selects s from the SAME upper before constructing
b,a,g and lambda. Coordinates simplify only the outer factor of h^f:
c is retained in split type and c*gamma in twisted type. Characteristic two
uses kappa=1; odd characteristic uses kappa=p. No character or root is reselected.
Actual source geometry and fixed-cover character population remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroRawCoordinateLangPowerR56
open scoped MatrixGroups

/-- The actual split field generator has f-th power one in the OUTER group. -/
theorem split_outer_power {Q : Type*} [Group Q] (f : ℕ)
    (coords : Q ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (phi : Q) (hphiCoord : coords phi = (Multiplicative.ofAdd 1, 1)) :
    phi ^ f = 1 := by
  apply coords.injective
  rw [map_pow, hphiCoord, map_one coords]
  apply Prod.ext
  · change (Multiplicative.ofAdd (1 : ZMod f)) ^ f = 1
    have ho : orderOf (Multiplicative.ofAdd (1 : ZMod f)) = f :=
      ZMod.addOrderOf_one f
    simpa only [ho] using pow_orderOf_eq_one (Multiplicative.ofAdd (1 : ZMod f))
  · change (1 : Multiplicative (ZMod 2)) ^ f = 1
    exact one_pow f

/-- The actual twisted field power is the SAME pinned graph generator. -/
theorem twisted_outer_power {Q : Type*} [Group Q] (f : ℕ)
    (coords : Q ≃* Multiplicative (ZMod (2 * f)))
    (phi gamma : Q) (hphiCoord : coords phi = Multiplicative.ofAdd 1)
    (hgammaCoord : coords gamma = Multiplicative.ofAdd (f : ZMod (2 * f))) :
    phi ^ f = gamma := by
  apply coords.injective
  rw [map_pow, hphiCoord, hgammaCoord, ← ofAdd_nsmul, Nat.smul_one_eq_cast]

/-- SAME raw odd split construction with its literal Lang power normalized. -/
theorem odd_split_from_raw_coordinates
    {K L N Z Q : Type*} [Field K] [Field L] [Finite K] [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m p : ℕ) [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (coords : Q ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hphiCoord : coords phi = (Multiplicative.ofAdd 1, 1))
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
         h ^ f = SemidirectProduct.inl ((a ^ p) ^ (m * s.val)) ∧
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
  have houterPower : phi ^ f = 1 := split_outer_power f coords phi hphiCoord
  have result := E6ZeroRawNeutralUpperLangR55.odd_split_from_raw (K := K) (L := L)
    F tau action i hi phi gamma hcompat hgraph houter f e m p
    hp hp5 hK hf hk hcop D theta upper htheta hA M hkill
    hpower hfixed B hgraphB hLangB htF
    j hker hjB hFj
  simpa only [houterPower, map_one, mul_one] using result

/-- SAME raw odd twisted construction with its literal Lang power normalized. -/
theorem odd_twisted_from_raw_coordinates
    {K L N Z Q : Type*} [Field K] [Field L] [Finite K] [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m p : ℕ) [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (coords : Q ≃* Multiplicative (ZMod (2 * f)))
    (hphiCoord : coords phi = Multiplicative.ofAdd 1)
    (hgammaCoord : coords gamma = Multiplicative.ofAdd (f : ZMod (2 * f)))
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
           SemidirectProduct.inr gamma ∧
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
  have houterPower : phi ^ f = gamma :=
    twisted_outer_power f coords phi gamma hphiCoord hgammaCoord
  have hpure : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ f =
      SemidirectProduct.inr gamma := by
    rw [← map_pow, houterPower]
  have result := E6ZeroRawNeutralUpperLangR55.odd_twisted_from_raw (K := K) (L := L)
    F tau action i hi phi gamma hcompat hgraph houter f e m p
    hp hp5 hK hf hk hcop D theta upper htheta hA M hkill
    hm hpure hgraphReturn hmiddle hfixed B hgraphB hLangB htF
    j hker hjB hFj
  simpa only [houterPower] using result

/-- SAME raw two split construction with its literal Lang power normalized. -/
theorem two_split_from_raw_coordinates
    {N Z Q : Type*} [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m : ℕ)
    (hf : f = m * 2 ^ e)
    (coords : Q ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hphiCoord : coords phi = (Multiplicative.ofAdd 1, 1))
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
         h ^ f = SemidirectProduct.inl ((a ^ 1) ^ (m * s.val)) ∧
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
  have houterPower : phi ^ f = 1 := split_outer_power f coords phi hphiCoord
  have result := E6ZeroRawNeutralUpperLangR55.two_split_from_raw
    F tau action i hi phi gamma hcompat hgraph houter f e m
    hf D theta upper htheta hA M hkill
    hpower hfixed B hgraphB hLangB htF
    u t hu ht hcomm huB htB hFu hFt
  simpa only [houterPower, map_one, mul_one] using result

/-- SAME raw two twisted construction with its literal Lang power normalized. -/
theorem two_twisted_from_raw_coordinates
    {N Z Q : Type*} [Group N] [Finite N] [Group Z] [Group Q] [Finite Q]
    (F tau : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f e m : ℕ)
    (hf : f = m * 2 ^ e)
    (coords : Q ≃* Multiplicative (ZMod (2 * f)))
    (hphiCoord : coords phi = Multiplicative.ofAdd 1)
    (hgammaCoord : coords gamma = Multiplicative.ofAdd (f : ZMod (2 * f)))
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
           SemidirectProduct.inr gamma ∧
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
  have houterPower : phi ^ f = gamma :=
    twisted_outer_power f coords phi gamma hphiCoord hgammaCoord
  have hpure : (SemidirectProduct.inr phi : N ⋊[action] Q) ^ f =
      SemidirectProduct.inr gamma := by
    rw [← map_pow, houterPower]
  have result := E6ZeroRawNeutralUpperLangR55.two_twisted_from_raw
    F tau action i hi phi gamma hcompat hgraph houter f e m
    hf D theta upper htheta hA M hkill
    hm hpure hgraphReturn hmiddle hfixed B hgraphB hLangB htF
    u t hu ht hcomm huB htB hFu hFt
  simpa only [houterPower] using result

end Feit.E6ZeroRawCoordinateLangPowerR56
