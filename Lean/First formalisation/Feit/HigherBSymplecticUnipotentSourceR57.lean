import Feit.GeneralReductiveDLSourceR57
import Feit.HigherBSingletonSymplecticFactorsR57
import Feit.AlgebraicSchemeBasePointsR8
import Feit.IntegerWeightSchemeCocharacterR6
import Feit.GroupSchemeNormTransportR12

/-! Precise positive-rank odd-characteristic Sp/DL source clauses.
The finite groups are the SAME paired-form factors. Their algebraic models
are identified on every coefficient algebra, with literal q-Frobenius and
finite matrix squares. The torus index contains ALL actual stable maximal
tori; character unipotence is nonzero pairing with the designated R_T(1).
GM 4.4.24 gives rational VALUES, not rational representations. GM 4.5.11
has no exception for these positive-rank odd-characteristic Sp groups.
These transparent propositions provide no inhabitant or model population.
GM 4.4.24's printed G rather than G^F is a minor notation slip only. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj MatrixGroups Classical
namespace Feit.HigherBSymplecticUnipotentSourceR57
open Matrix AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open HigherBSingletonSymplecticFactorsR57 ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

abbrev FactorIndex (u v : ℕ) (s : Bool) := Fin (if s then 2*v else 2*u)

/-- The geometric matrix is obtained from the actual closed representation. -/
def geometricMatrix (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I]
    {G : Grp (Over (Spec (CommRingCat.of K)))}
    (rho : G ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K I)
    (x : base K ⟶ G.X) : Matrix.GeneralLinearGroup I K :=
  GeneralLinearAffineGroupR6.pointEquiv K I (CommAlgCat.of K K)
    ((AlgebraicSchemeBasePointsR8.pointEquiv K G).symm x ≫ rho.hom.hom)

/-- The SAME actual algebraic Sp and its original finite paired-form factor. -/
structure Model (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    (u v : ℕ) (s : Bool) where
  G : Grp (Over (Spec (CommRingCat.of K)))
  rho : G ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K (FactorIndex u v s)
  closed : IsClosedImmersion rho.hom.hom.left
  fullImage : ∀ (A : CommAlgCat K) (g : Matrix.GeneralLinearGroup (FactorIndex u v s) A),
    (∃ x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ G.X,
      GeneralLinearAffineGroupR6.pointEquiv K (FactorIndex u v s) A
        (x ≫ rho.hom.hom) = g) ↔
      g.valᵀ * (factorForm F u v s).map ((algebraMap K A).comp (algebraMap F K)) *
        g.val = (factorForm F u v s).map ((algebraMap K A).comp (algebraMap F K))
  sigma : End G
  finiteModel : FiniteModelSteinbergR11.Domain F K G sigma
  frobenius : ∀ (x : base K ⟶ G.X) i j,
    geometricMatrix K (FactorIndex u v s) rho (x ≫ sigma.hom.hom) i j =
      (geometricMatrix K (FactorIndex u v s) rho x i j) ^ Fintype.card F
  finiteEquiv : fixedPoints K sigma ≃* factorGroup F u v s
  finite_matrix : ∀ (x : fixedPoints K sigma) i j,
    geometricMatrix K (FactorIndex u v s) rho x.val i j =
      algebraMap F K ((finiteEquiv x).val.val i j)

/-- Over the algebraically closed coefficient field, the literal split torus condition. -/
def IsTorus (K : Type) [Field K]
    (T : Grp (Over (Spec (CommRingCat.of K)))) : Prop :=
  ∃ m : ℕ, Nonempty (T ≅ IntegerWeightSchemeCocharacterR6.diagonalGroup K (Fin m))

/-- Full actual stable maximal-torus domain; no external enumeration or labels. -/
structure TorusIndex (K : Type) [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) (sigma : End G) where
  T : Grp (Over (Spec (CommRingCat.of K)))
  i : T ⟶ G
  closed : IsClosedImmersion i.hom.hom.left
  torus : IsTorus K T
  maximal : ∀ (T' : Grp (Over (Spec (CommRingCat.of K)))) (j : T' ⟶ G),
    IsClosedImmersion j.hom.hom.left → IsTorus K T' →
      ∀ f : T ⟶ T', f ≫ j = i → IsIso f
  sigmaT : End T
  stable : sigmaT ≫ i = i ≫ sigma

private def pointIso (K : Type) [Field K]
    {G H : Grp (Over (Spec (CommRingCat.of K)))} (e : G ≅ H) :
    (base K ⟶ G.X) ≃* (base K ⟶ H.X) where
  toFun x := x ≫ e.hom.hom.hom
  invFun x := x ≫ e.inv.hom.hom
  left_inv x := by
    have he := congrArg (fun f : G ⟶ G => f.hom.hom) e.hom_inv_id
    change e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 G.X at he
    change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
    rw [Category.assoc, he, Category.comp_id]
  right_inv x := by
    have he := congrArg (fun f : H ⟶ H => f.hom.hom) e.inv_hom_id
    change e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 H.X at he
    change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
    rw [Category.assoc, he, Category.comp_id]
  map_mul' x y := MonObj.mul_comp x y _

private def fixedIso (K : Type) [Field K]
    {G H : Grp (Over (Spec (CommRingCat.of K)))}
    (e : G ≅ H) (sigmaG : End G) (sigmaH : End H)
    (hs : sigmaG ≫ e.hom = e.hom ≫ sigmaH) :
    fixedPoints K sigmaG ≃* fixedPoints K sigmaH := by
  let q := pointIso K e
  have hc : ∀ x, q (pointEnd K sigmaG x) = pointEnd K sigmaH (q x) :=
    GroupSchemeNormTransportR12.point_intertwines K e.hom sigmaG sigmaH hs
  exact
    { toFun := fun x => ⟨q x.val, (hc x.val).symm.trans (congrArg q x.property)⟩
      invFun := fun x => ⟨q.symm x.val, by
        change pointEnd K sigmaG (q.symm x.val) = q.symm x.val
        apply q.injective
        rw [hc, q.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (q.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (q.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (q.map_mul x.val y.val) }

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {u v : ℕ} {s : Bool}

/-- The exact torus/Borel model of the designated general DL construction. -/
structure TorusRealization (M : Model F K u v s) (t : TorusIndex K M.G M.sigma) where
  data : GeneralReductiveDLSourceR57.Model F K
  upper : data.G ≅ M.G
  lower : data.M ≅ t.T
  upperFrobenius : data.sigma ≫ upper.hom = upper.hom ≫ M.sigma
  lowerFrobenius : data.sigmaM ≫ lower.hom = lower.hom ≫ t.sigmaT
  inclusion : data.iM ≫ data.iP ≫ upper.hom = lower.hom ≫ t.i

/-- The fixed-point dictionary is derived from the SAME upper scheme isomorphism. -/
def torusFiniteEquiv (M : Model F K u v s) (t : TorusIndex K M.G M.sigma)
    (D : TorusRealization M t) : fixedPoints K D.data.sigma ≃* factorGroup F u v s :=
  (fixedIso K D.upper D.data.sigma M.sigma D.upperFrobenius).trans M.finiteEquiv

/-- One designated model for EVERY actual stable maximal torus. No R is supplied here. -/
abbrev TorusModels (M : Model F K u v s) :=
  ∀ t : TorusIndex K M.G M.sigma, TorusRealization M t

/-- The literal trivial-source DL function, on the SAME finite factor. -/
def torusCharacter (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (M : Model F K u v s) (D : TorusModels M) (t : TorusIndex K M.G M.sigma) :
    factorGroup F u v s → ℂ :=
  fun x => (P.induction (D t).data (fun _ => 1)
    ((torusFiniteEquiv M t (D t)).symm x) : ℂ)

/-- GM 2.3.8: nonzero, possibly negative, trivial-source DL multiplicity. -/
def Occurs (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (M : Model F K u v s) (D : TorusModels M) (chi : Irr (factorGroup F u v s)) : Prop :=
  ∃ t : TorusIndex K M.G M.sigma, characterInnerProduct (torusCharacter P M D t) (chi : _ → ℂ) ≠ 0

abbrev UnipotentCharacter
    (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (M : Model F K u v s) (D : TorusModels M) :=
  {chi : Irr (factorGroup F u v s) // Occurs P M D chi}

/-- GM 4.4.24 at ONE designated actual DL/compact-support construction.
The fixed P and C are not universally quantified inside this proposition. -/
def RationalValueInput
    (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (p : ℕ) [CharP K p] (C : PublishedCompactSupport K p) : Prop :=
  ∀ (u v : ℕ), (2 : F) ≠ 0 → 1 ≤ u → u < v →
    ∀ (s : Bool) (M : Model F K u v s) (D : TorusModels M),
      p.Prime → GeneralReductiveDLSourceR57.ConstructionInput P →
      GeneralReductiveDLSourceR57.OrdinaryInput P C →
      ∀ chi : Irr (factorGroup F u v s), Occurs P M D chi →
        ∀ x, ∃ c : ℚ, chi x = (c : ℂ)

/-- GM 4.5.11 at the SAME designated construction; no odd-Sp exception.
Registration supplies this clause only for the actual published P and C. -/
def AutomorphismInput
    (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (p : ℕ) [CharP K p] (C : PublishedCompactSupport K p) : Prop :=
  ∀ (u v : ℕ), (2 : F) ≠ 0 → 1 ≤ u → u < v →
    ∀ (s : Bool) (M : Model F K u v s) (D : TorusModels M),
      p.Prime → GeneralReductiveDLSourceR57.ConstructionInput P →
      GeneralReductiveDLSourceR57.OrdinaryInput P C →
      ∀ chi : Irr (factorGroup F u v s), Occurs P M D chi →
        ∀ (alpha : MulAut (factorGroup F u v s)) x, chi (alpha x) = chi x

end Feit.HigherBSymplecticUnipotentSourceR57
