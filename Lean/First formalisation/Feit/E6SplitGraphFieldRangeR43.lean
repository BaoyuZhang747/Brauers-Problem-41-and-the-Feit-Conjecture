import Feit.FixedFrobeniusRestrictionR6
import Feit.CommutantRangeExtensionR18

/-!
The split e6:involution Step 2 joint extension on one literal primitive range.
The graph and field generators retain periods 2 and f and their prescribed
operators. The semidirect product and cyclic homomorphisms are reused from
existing APIs. Actual Hecke presentation/support and coefficient fields remain
separate inputs; no whole E6 family result is asserted.
-/
noncomputable section
namespace Feit.E6SplitGraphFieldRangeR43
open Representation HeckeBlockRangeCorrectionR14
open FixedFrobeniusRestrictionR6

section Products
variable {T : Type*} [Group T]

theorem cyclicHom_val (n : ℕ) [NeZero n] (a : T) (ha : a ^ n = 1)
    (x : Multiplicative (ZMod n)) :
    cyclicHom n a ha x = a ^ x.toAdd.val := by
  have hx : Multiplicative.ofAdd (x.toAdd.val : ZMod n) = x := by
    exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val x.toAdd)
  calc
    cyclicHom n a ha x = cyclicHom n a ha (Multiplicative.ofAdd (x.toAdd.val : ZMod n)) :=
      congrArg (cyclicHom n a ha) hx.symm
    _ = a ^ x.toAdd.val := cyclicHom_nat n a ha x.toAdd.val

def productHom (n m : ℕ) [NeZero n] [NeZero m] (a b : T)
    (ha : a ^ n = 1) (hb : b ^ m = 1) (hab : Commute a b) :
    Multiplicative (ZMod n) × Multiplicative (ZMod m) →* T where
  toFun z := cyclicHom n a ha z.1 * cyclicHom m b hb z.2
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one, mul_one]
  map_mul' x y := by
    have hc : Commute (cyclicHom n a ha y.1) (cyclicHom m b hb x.2) := by
      rw [cyclicHom_val, cyclicHom_val]
      exact hab.pow_pow _ _
    simpa only [Prod.fst_mul, Prod.snd_mul, map_mul] using
      hc.mul_mul_mul_comm (cyclicHom n a ha x.1) (cyclicHom m b hb y.2)

theorem productHom_left (n m : ℕ) [NeZero n] [NeZero m] (a b : T)
    (ha : a ^ n = 1) (hb : b ^ m = 1) (hab : Commute a b) :
    productHom n m a b ha hb hab (Multiplicative.ofAdd 1, 1) = a := by
  change cyclicHom n a ha (Multiplicative.ofAdd (1 : ZMod n)) *
    cyclicHom m b hb 1 = a
  rw [(cyclicHom m b hb).map_one, mul_one]
  simpa only [Nat.cast_one, pow_one] using cyclicHom_nat n a ha 1

theorem productHom_right (n m : ℕ) [NeZero n] [NeZero m] (a b : T)
    (ha : a ^ n = 1) (hb : b ^ m = 1) (hab : Commute a b) :
    productHom n m a b ha hb hab (1, Multiplicative.ofAdd 1) = b := by
  change cyclicHom n a ha 1 * cyclicHom m b hb (Multiplicative.ofAdd (1 : ZMod m)) = b
  rw [(cyclicHom n a ha).map_one, one_mul]
  simpa only [Nat.cast_one, pow_one] using cyclicHom_nat m b hb 1

end Products

section Covariance
variable {G T : Type*} [Group G] [Group T]
  (D : G →* T) (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (C P : T) (hC : C ^ 2 = 1) (hP : P ^ f = 1) (hCP : Commute C P)
  (hcovC : ∀ g, D (gamma g) = C * D g * C⁻¹)
  (hcovP : ∀ g, D (phi g) = P * D g * P⁻¹)

include hcovC hcovP in
/-- Covariance for every graph-field pair follows from the two generators. -/
theorem product_covariance (z : Multiplicative (ZMod 2) × Multiplicative (ZMod f)) :
    D.comp (productHom 2 f gamma phi hgamma hphi hgp z).toMonoidHom =
      (MulAut.conj (productHom 2 f C P hC hP hCP z)).toMonoidHom.comp D := by
  have hg : (gamma, MulAut.conj C) ∈ CyclicQuotientActionExtension.intertwiningPairs D := hcovC
  have hp : (phi, MulAut.conj P) ∈ CyclicQuotientActionExtension.intertwiningPairs D := hcovP
  have h := (CyclicQuotientActionExtension.intertwiningPairs D).mul_mem
    ((CyclicQuotientActionExtension.intertwiningPairs D).pow_mem hg z.1.toAdd.val)
    ((CyclicQuotientActionExtension.intertwiningPairs D).pow_mem hp z.2.toAdd.val)
  apply MonoidHom.ext
  intro g
  have hh := h g
  change D ((gamma ^ z.1.toAdd.val * phi ^ z.2.toAdd.val) g) =
    ((MulAut.conj C) ^ z.1.toAdd.val * (MulAut.conj P) ^ z.2.toAdd.val) (D g) at hh
  simpa only [productHom, MonoidHom.coe_mk, OneHom.coe_mk, cyclicHom_val,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Prod.fst_mul, Prod.snd_mul,
    ← map_pow, ← map_mul, MulAut.conj_apply] using hh

end Covariance

section Representation
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V) (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (C P : (Module.End K V)ˣ) (hC : C ^ 2 = 1) (hP : P ^ f = 1) (hCP : Commute C P)
  (hcovC : ∀ g, C.val * rho g * C.inv = rho (gamma g))
  (hcovP : ∀ g, P.val * rho g * P.inv = rho (phi g))

abbrev Actors (f : ℕ) := Multiplicative (ZMod 2) × Multiplicative (ZMod f)

abbrev Ambient := G ⋊[productHom 2 f gamma phi hgamma hphi hgp] Actors f

/-- One representation of the actual split graph-field semidirect product. -/
def jointRepresentation : Representation K (Ambient gamma phi f hgamma hphi hgp) V :=
  (Units.coeHom (Module.End K V)).comp
    (SemidirectProduct.lift rho.asGroupHom (productHom 2 f C P hC hP hCP)
      (product_covariance rho.asGroupHom gamma phi f hgamma hphi hgp C P hC hP hCP
        (fun g => by apply Units.ext; exact (hcovC g).symm)
        (fun g => by apply Units.ext; exact (hcovP g).symm)))

theorem jointRepresentation_inl (g : G) :
    jointRepresentation rho gamma phi f hgamma hphi hgp C P hC hP hCP hcovC hcovP
      (SemidirectProduct.inl g) = rho g := by
  change rho g * (productHom 2 f C P hC hP hCP 1).val = rho g
  rw [(productHom 2 f C P hC hP hCP).map_one, Units.val_one, mul_one]

theorem jointRepresentation_graph :
    jointRepresentation rho gamma phi f hgamma hphi hgp C P hC hP hCP hcovC hcovP
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) = C.val := by
  change rho 1 * (productHom 2 f C P hC hP hCP (Multiplicative.ofAdd 1, 1)).val = C.val
  rw [rho.map_one, one_mul, productHom_left]

theorem jointRepresentation_field :
    jointRepresentation rho gamma phi f hgamma hphi hgp C P hC hP hCP hcovC hcovP
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) = P.val := by
  change rho 1 * (productHom 2 f C P hC hP hCP (1, Multiplicative.ofAdd 1)).val = P.val
  rw [rho.map_one, one_mul, productHom_right]

variable (hcommC : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (hcommP : ∀ a : IntertwiningMap rho rho, Commute P.val a.toLinearMap)

include hCP in
theorem same_range_commute (e : IntertwiningMap rho rho) :
    Commute (rangeUnit e.toLinearMap C (hcommC e))
      (rangeUnit e.toLinearMap P (hcommP e)) := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change C.val (P.val (x : V)) = P.val (C.val (x : V))
  exact LinearMap.congr_fun (congrArg Units.val hCP.eq) (x : V)

/-- Both prescribed operators act on the same literal range. In particular no
second primitive idempotent or separately chosen extension is an input. -/
def onRange (e : IntertwiningMap rho rho) :
    Representation K (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range e.toLinearMap) :=
  jointRepresentation e.range.toRepresentation gamma phi f hgamma hphi hgp
    (rangeUnit e.toLinearMap C (hcommC e)) (rangeUnit e.toLinearMap P (hcommP e))
    (rangeUnit_pow _ _ _ 2 hC) (rangeUnit_pow _ _ _ f hP)
    (same_range_commute rho C P hCP hcommC hcommP e)
    (CommutantRangeExtensionR18.range_covariance rho C hcommC gamma hcovC e)
    (CommutantRangeExtensionR18.range_covariance rho P hcommP phi hcovP e)

theorem onRange_inl (e : IntertwiningMap rho rho) (g : G) :
    onRange rho gamma phi f hgamma hphi hgp C P hC hP hCP hcovC hcovP hcommC hcommP e
      (SemidirectProduct.inl g) = e.range.toRepresentation g :=
  jointRepresentation_inl _ _ _ _ _ _ _ _ _ _ _ _ _ _ g

theorem onRange_graph (e : IntertwiningMap rho rho) (x : LinearMap.range e.toLinearMap) :
    (onRange rho gamma phi f hgamma hphi hgp C P hC hP hCP hcovC hcovP hcommC hcommP e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) = C.val (x : V) := by
  have h := jointRepresentation_graph e.range.toRepresentation gamma phi f hgamma hphi hgp
    (rangeUnit e.toLinearMap C (hcommC e)) (rangeUnit e.toLinearMap P (hcommP e))
    (rangeUnit_pow _ _ _ 2 hC) (rangeUnit_pow _ _ _ f hP)
    (same_range_commute rho C P hCP hcommC hcommP e)
    (CommutantRangeExtensionR18.range_covariance rho C hcommC gamma hcovC e)
    (CommutantRangeExtensionR18.range_covariance rho P hcommP phi hcovP e)
  exact congrArg (fun T : Module.End K (LinearMap.range e.toLinearMap) => (T x : V)) h

theorem onRange_field (e : IntertwiningMap rho rho) (x : LinearMap.range e.toLinearMap) :
    (onRange rho gamma phi f hgamma hphi hgp C P hC hP hCP hcovC hcovP hcommC hcommP e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = P.val (x : V) := by
  have h := jointRepresentation_field e.range.toRepresentation gamma phi f hgamma hphi hgp
    (rangeUnit e.toLinearMap C (hcommC e)) (rangeUnit e.toLinearMap P (hcommP e))
    (rangeUnit_pow _ _ _ 2 hC) (rangeUnit_pow _ _ _ f hP)
    (same_range_commute rho C P hCP hcommC hcommP e)
    (CommutantRangeExtensionR18.range_covariance rho C hcommC gamma hcovC e)
    (CommutantRangeExtensionR18.range_covariance rho P hcommP phi hcovP e)
  exact congrArg (fun T : Module.End K (LinearMap.range e.toLinearMap) => (T x : V)) h

end Representation

section Correction
open HeckeBlockCorrectionR14
variable {K G V A : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Semiring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A →ₐ[K] IntertwiningMap rho rho)
  (Gamma Phi : (Module.End K V)ˣ) (B : Aˣ)

/-- Field commutation survives the prescribed Hecke correction. -/
theorem corrected_graph_commutes_field (hGP : Commute Gamma Phi)
    (hB : Commute Phi.val (actionMap rho alpha (B : A))) :
    Commute (corrected rho alpha Gamma B) Phi := by
  have hb : Commute (actingUnit rho alpha B) Phi := by
    apply Units.ext
    exact hB.eq.symm
  exact hGP.mul_left hb.inv_left

end Correction
end Feit.E6SplitGraphFieldRangeR43