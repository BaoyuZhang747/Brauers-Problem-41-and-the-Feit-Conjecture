import Feit.EvenDOriginalProductModelsR58

/-! Reindex the already selected radical and full-intersection quotients at
the actual product parabolic factorization. No quotient is selected again.
The original R is retained verbatim. Equality induction transports the
whole pullback family for P, including its possibly nonreduced subgroup.
The quotient isomorphisms, map/action squares and orbit square are explicit;
none is a definitional-identity or trace-comparison premise. These formulas
specialize to the constant degree-zero and varying degree-value models.
The exact original normal actions, six regularity facts and common dual/
Frobenius/series interpretation remain subsequent applications. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalProductQuotientsR58
open AlgebraicHomogeneousQuotientStatementR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalProductModelsR58
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientIntersectionMapR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {k : Type} [Field k]

/- The private equality inductions do not assert quotient invariance under
an arbitrary isomorphism. Both endpoint inclusions are literally equal. -/
private def castQ {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (Q : QuotientData k G U i0) :
    QuotientData k G U i1 := h.symm ▸ Q

private def castP {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    QuotientData k G (pullback i1 j) (pullback.fst i1 j ≫ i1) := h.symm ▸ P

private theorem castQ_obj {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (Q : QuotientData k G U i0) :
    (castQ h Q).quotient = Q.quotient := by
  cases h
  rfl

private theorem castP_obj {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    (castP h j P).quotient = P.quotient := by
  cases h
  rfl

private theorem castQ_map {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (Q : QuotientData k G U i0) :
    (castQ h Q).quotientMap ≫ eqToHom (castQ_obj h Q) = Q.quotientMap := by
  cases h
  change Q.quotientMap ≫ 𝟙 Q.quotient = Q.quotientMap
  exact Category.comp_id _

private theorem castP_map {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    (castP h j P).quotientMap ≫ eqToHom (castP_obj h j P) = P.quotientMap := by
  cases h
  change P.quotientMap ≫ 𝟙 P.quotient = P.quotientMap
  exact Category.comp_id _

private theorem castQ_action {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (Q : QuotientData k G U i0) :
    (castQ h Q).action ≫ eqToHom (castQ_obj h Q) =
      prod.map (𝟙 G.X) (eqToHom (castQ_obj h Q)) ≫ Q.action := by
  cases h
  change Q.action ≫ 𝟙 Q.quotient = prod.map (𝟙 G.X) (𝟙 Q.quotient) ≫ Q.action
  simp only [prod.map_id_id, Category.comp_id, Category.id_comp]

private theorem castP_action {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    (castP h j P).action ≫ eqToHom (castP_obj h j P) =
      prod.map (𝟙 G.X) (eqToHom (castP_obj h j P)) ≫ P.action := by
  cases h
  change P.action ≫ 𝟙 P.quotient = prod.map (𝟙 G.X) (𝟙 P.quotient) ≫ P.action
  simp only [prod.map_id_id, Category.comp_id, Category.id_comp]

private theorem cast_orbit {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (Q : QuotientData k G U i0) (R : QuotientData k G V j)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    orbit k i1 j (castQ h Q) R (castP h j P) ≫
        prod.map (eqToHom (castQ_obj h Q)) (𝟙 R.quotient) =
      eqToHom (castP_obj h j P) ≫ orbit k i0 j Q R P := by
  cases h
  change orbit k i0 j Q R P ≫ prod.map (𝟙 Q.quotient) (𝟙 R.quotient) =
    𝟙 P.quotient ≫ orbit k i0 j Q R P
  simp only [prod.map_id_id, Category.comp_id, Category.id_comp]

variable {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
  {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
  (A : ImageParabolics D J n M ell)

/-- Public projection consequence of the actual component radical equations.
For the two constructed models this is their composite iU followed by iP. -/
theorem product_radical_factor :
    inclusion k J A.P (fun a => (image D (n a)).J) A.iU ≫
      inclusion k J (fun _ => D.G) A.P A.iP =
    inclusion k J (fun _ => D.G) (fun a => (image D (n a)).J)
      (fun a => (image D (n a)).j) := by
  apply Pi.hom_ext
  intro a
  rw [Category.assoc, inclusion_projection, ← Category.assoc,
    inclusion_projection, Category.assoc, A.factorU, inclusion_projection]

/-- The common product Levi inclusion is derived from the same A.factorM. -/
theorem product_levi_factor :
    inclusion k J A.P (fun _ => M) A.iM ≫
      inclusion k J (fun _ => D.G) A.P A.iP =
    inclusion k J (fun _ => D.G) (fun _ => M) (fun _ => ell) := by
  apply Pi.hom_ext
  intro a
  rw [Category.assoc, inclusion_projection, ← Category.assoc,
    inclusion_projection, Category.assoc, A.factorM, inclusion_projection]

local notation "Gprod" => (∏ᶜ fun _ : J => D.G)
local notation "Uprod" => (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
local notation "iOriginal" =>
  (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))
local notation "iModel" =>
  (inclusion k J A.P (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) A.iU ≫
    inclusion k J (fun _ => D.G) A.P A.iP)

variable {V : Grp (Over (Spec (CommRingCat.of k)))} (j : V ⟶ (∏ᶜ fun _ : J => D.G))
  (Q : QuotientData k (∏ᶜ fun _ : J => D.G) (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))))
  (R : QuotientData k (∏ᶜ fun _ : J => D.G) V j)
  (P : QuotientData k (∏ᶜ fun _ : J => D.G) (pullback (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j)
    (pullback.fst (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j ≫ (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))))

/-- Reuse the original radical quotient at the model's composite inclusion. -/
def radicalQuotient : QuotientData k Gprod Uprod iModel :=
  castQ (product_radical_factor A) Q

/-- Reindex the entire intersection subgroup and inclusion simultaneously. -/
def intersectionQuotient : QuotientData k Gprod (pullback iModel j)
    (pullback.fst iModel j ≫ iModel) :=
  castP (product_radical_factor A) j P

def radicalQuotientIso : (radicalQuotient A Q).quotient ≅ Q.quotient :=
  eqToIso (castQ_obj (product_radical_factor A) Q)

def intersectionQuotientIso : (intersectionQuotient A j P).quotient ≅ P.quotient :=
  eqToIso (castP_obj (product_radical_factor A) j P)

theorem radicalQuotient_square :
    (radicalQuotient A Q).quotientMap ≫ (radicalQuotientIso A Q).hom =
      Q.quotientMap :=
  castQ_map (product_radical_factor A) Q

theorem intersectionQuotient_square :
    (intersectionQuotient A j P).quotientMap ≫ (intersectionQuotientIso A j P).hom =
      P.quotientMap :=
  castP_map (product_radical_factor A) j P

theorem radicalQuotient_action :
    (radicalQuotient A Q).action ≫ (radicalQuotientIso A Q).hom =
      prod.map (𝟙 (Gprod).X) (radicalQuotientIso A Q).hom ≫ Q.action :=
  castQ_action (product_radical_factor A) Q

theorem intersectionQuotient_action :
    (intersectionQuotient A j P).action ≫ (intersectionQuotientIso A j P).hom =
      prod.map (𝟙 (Gprod).X) (intersectionQuotientIso A j P).hom ≫ P.action :=
  castP_action (product_radical_factor A) j P

/-- The original R and both chosen Q/P values occur in the exact orbit square. -/
theorem orbit_square :
    orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P) ≫
        prod.map (radicalQuotientIso A Q).hom (𝟙 R.quotient) =
      (intersectionQuotientIso A j P).hom ≫ orbit k iOriginal j Q R P :=
  cast_orbit (product_radical_factor A) j Q R P

end Feit.EvenDOriginalProductQuotientsR58
