import Feit.RationalStandardPrimitiveR18
import Feit.SourceHeckeSelectedCopyReturnR15
import Feit.HeckeRationalComponentSemilinearR16
import Feit.RepresentationRangeCarrierR14

/-! Enumerate an actual irreducible constituent, then transport the prescribed
selected-component extension to its original carrier. One extension is chosen
before all coefficient responses; every response retains the original quotient
character. The rational splitting and selected B/innerness/period are explicit. -/

noncomputable section
namespace Feit.RationalConstituentExtensionsR18
open TensorProduct Representation StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open RationalMatrixBaseChangeR2 RationalHeckeCornerR2 SourceHeckeCornerR2
open MatrixComponentRangeR14 CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K A G V W ι : Type*} [Field K] [CharZero K] [Ring A] [Algebra ℚ A]
  [Group G] [Finite G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n) (rho : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] IntertwiningMap rho rho)
  (i : ι) (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    D.val * (component n rho (matrixDecomposition n eA rho alpha) i M).toLinearMap * D.inv =
      (component n rho (matrixDecomposition n eA rho alpha) i (B.val * M * B.inv)).toLinearMap)
  (psi : MulAut G) (hD : ∀ g, D.val * rho g * D.inv = rho (psi g))
  (hDp : D ^ orderOf psi = 1) (hBp : B ^ orderOf psi = 1)
  (e : A) (he : IsPrimitive e) (hi : eA e i ≠ 0)
  (tau : Representation K G W) (t : Representation.Equiv tau (image rho alpha e).range.toRepresentation)

local notation "Rng" => SourceHeckeSelectedCopiesR15.extension
  n eA rho alpha i D B hinner psi hD hDp hBp e he hi

/-- Pull back the already constructed selected extension along the actual constituent equivalence. -/
def extension : Representation K (Ambient psi) W :=
  t.symm.toLinearEquiv.conjRingEquiv.toMonoidHom.comp (Rng)

local notation "Ext" => extension n eA rho alpha i D B hinner psi hD hDp hBp e he hi tau t

theorem extension_apply (a : Ambient psi) (x : W) :
    t ((Ext) a x) = (Rng) a (t x) := by
  change t (t.symm ((Rng) a (t x))) = _
  exact t.right_inv _

theorem extension_inl (g : G) : (Ext) (SemidirectProduct.inl g) = tau g := by
  apply LinearMap.ext
  intro x
  apply t.injective
  change t ((Ext) (SemidirectProduct.inl g) x) = t (tau g x)
  rw [extension_apply, SourceHeckeSelectedCopiesR15.extension_inl]
  exact (LinearMap.congr_fun (t.isIntertwining' g) x).symm

theorem extension_generator_apply (x : W) :
    (t ((Ext) (generatorElement psi) x) : V) =
      D.val (component n rho (matrixDecomposition n eA rho alpha) i B.inv (t x : V)) := by
  rw [extension_apply]
  exact SourceHeckeSelectedCopiesR15.extension_generator_apply
    n eA rho alpha i D B hinner psi hD hDp hBp e he hi (t x)

theorem extension_irreducible [IsIrreducible tau] : IsIrreducible (Ext) := by
  have hrest : (Ext).comp (normal psi).subtype = normalRepresentation psi tau := by
    apply MonoidHom.ext
    intro a
    obtain ⟨g, rfl⟩ := (normalEquiv psi).surjective a
    change (Ext) (SemidirectProduct.inl g) = tau g
    exact extension_inl n eA rho alpha i D B hinner psi hD hDp hBp e he hi tau t g
  letI : IsIrreducible (normalRepresentation psi tau) :=
    (isIrreducible_comp_iff_of_surjective tau (normalEquiv psi).symm.toMonoidHom
      (normalEquiv psi).symm.surjective).mpr inferInstance
  letI : IsIrreducible ((Ext).comp (normal psi).subtype) := hrest.symm ▸ inferInstance
  exact ModularCyclicExtension.irreducible_of_restriction (normal psi) (Ext)

local instance (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

variable (sigma : K ≃+* K) (S : V ≃ₛₗ[sigma.toRingHom] V)
  (hFix : RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma S)

local notation "Tng" => HeckeBlockRangeCorrectionR14.semilinearRange rho alpha.toAlgHom
  (1 ⊗ₜ[ℚ] e) sigma S
    (HeckeRationalComponentSemilinearR16.image_commutes rho alpha sigma S hFix e)

/-- The response is the SAME original S restricted and conjugated by the SAME t. -/
def response : W ≃ₛₗ[sigma.toRingHom] W :=
  (t.toLinearEquiv.trans (Tng)).trans t.symm.toLinearEquiv

theorem response_compatible (x : W) :
    t (response rho alpha e tau t sigma S hFix x) = (Tng) (t x) := by
  change t (t.symm ((Tng) (t x))) = _
  exact t.right_inv _

theorem response_apply (x : W) :
    (t (response rho alpha e tau t sigma S hFix x) : V) = S (t x : V) := by
  rw [response_compatible]
  rfl

theorem extension_return (nu : Ambient psi ⧸ normal psi →* Kˣ)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hSB : ∀ x, S (component n rho (matrixDecomposition n eA rho alpha) i B.val x) =
      component n rho (matrixDecomposition n eA rho alpha) i B.val (S x))
    (hSD : ∀ x, S (D.val x) = (nu (generator psi) : K) • D.val (S x))
    (a : Ambient psi) (x : W) :
    response rho alpha e tau t sigma S hFix ((Ext) a x) =
      (nu (QuotientGroup.mk' (normal psi) a) : K) •
        (Ext) a (response rho alpha e tau t sigma S hFix x) := by
  apply t.injective
  change t (response rho alpha e tau t sigma S hFix ((Ext) a x)) =
    t ((nu (QuotientGroup.mk' (normal psi) a) : K) •
      (Ext) a (response rho alpha e tau t sigma S hFix x))
  rw [map_smul, response_compatible, extension_apply, extension_apply, response_compatible]
  exact SourceHeckeSelectedCopyReturnR15.extension_semilinear_return
    n eA rho alpha i D B hinner psi hD hDp hBp e he hi sigma S nu hSrho
    (HeckeRationalComponentSemilinearR16.image_commutes rho alpha sigma S hFix e)
    (HeckeRationalComponentSemilinearR16.component_one_commutes n eA rho alpha sigma S hFix i)
    hSB hSD a (t x)

include hD hDp in
/-- No constituent is supplied as a range. The original nonzero intertwiner
selects its factor and equivalence before the extension and all responses.
Rational B provenance discharges B fixedness; its existence is not asserted. -/
theorem all_constituents (j0 : ∀ k, n k) [IsIrreducible tau]
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ k, ∃ u : Representation.Equiv tau
        (rationalImage n eA rho alpha k (j0 k)).range.toRepresentation,
      ∀ (C : (Matrix (n k) (n k) K)ˣ)
        (hc : ∀ M : Matrix (n k) (n k) K,
          D.val * (component n rho (matrixDecomposition n eA rho alpha) k M).toLinearMap *
            D.inv = (component n rho (matrixDecomposition n eA rho alpha) k
              (C.val * M * C.inv)).toLinearMap)
        (hcp : C ^ orderOf psi = 1),
      ∃ R : Representation K (Ambient psi) W,
        IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
        (∀ x, (u (R (generatorElement psi) x) : V) =
          D.val (component n rho (matrixDecomposition n eA rho alpha) k C.inv (u x : V))) ∧
        ∀ (b : Matrix (n k) (n k) ℚ) (hb : C.val = b.map (algebraMap ℚ K))
          (sig : K ≃+* K) (S0 : V ≃ₛₗ[sig.toRingHom] V)
          (nu : Ambient psi ⧸ normal psi →* Kˣ),
          RationalHeckeSemilinearR2.FixesRationalAction rho alpha sig S0 →
          (∀ g x, S0 (rho g x) = rho g (S0 x)) →
          (∀ x, S0 (D.val x) = (nu (generator psi) : K) • D.val (S0 x)) →
          ∃ U : W ≃ₛₗ[sig.toRingHom] W,
            (∀ x, (u (U x) : V) = S0 (u x : V)) ∧
            ∀ a x, U (R a x) =
              (nu (QuotientGroup.mk' (normal psi) a) : K) • R a (U x) := by
  obtain ⟨k, ⟨u0⟩, _⟩ := SourceHeckeCornerR2.all_constituents n eA rho alpha j0 tau f hf
  let u := u0.trans (RepresentationRangeCarrierR14.rangeRepresentationEquiv rho
    (rationalImage n eA rho alpha k (j0 k)))
  refine ⟨k, u, ?_⟩
  intro C hc hcp
  let p := rationalIdempotent n eA k (j0 k)
  have hp : IsPrimitive p := RationalStandardPrimitiveR18.rational_primitive n eA k (j0 k)
  have hk : eA p k ≠ 0 := RationalStandardPrimitiveR18.rational_factor_ne_zero n eA k (j0 k)
  let v : Representation.Equiv tau (image rho alpha p).range.toRepresentation := u
  let R := extension n eA rho alpha k D C hc psi hD hDp hcp p hp hk tau v
  refine ⟨R, extension_irreducible n eA rho alpha k D C hc psi hD hDp hcp p hp hk tau v,
    extension_inl n eA rho alpha k D C hc psi hD hDp hcp p hp hk tau v,
    extension_generator_apply n eA rho alpha k D C hc psi hD hDp hcp p hp hk tau v, ?_⟩
  intro b hb sig S0 nu hF hSr hSD
  have hSB : ∀ x,
      S0 (component n rho (matrixDecomposition n eA rho alpha) k C.val x) =
        component n rho (matrixDecomposition n eA rho alpha) k C.val (S0 x) := by
    rw [hb]
    exact HeckeRationalComponentSemilinearR16.component_rational_commutes
      n eA rho alpha sig S0 hF k b
  refine ⟨response rho alpha p tau v sig S0 hF,
    response_apply rho alpha p tau v sig S0 hF, ?_⟩
  exact extension_return n eA rho alpha k D C hc psi hD hDp hcp p hp hk tau v
    sig S0 hF nu hSr hSB hSD

end Feit.RationalConstituentExtensionsR18
