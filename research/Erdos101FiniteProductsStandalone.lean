import Mathlib
import FormalConjectures.ErdosProblems.«101»

-- Credit: @ubuwaits

/-!
# Finite products and the four-point-line problem

For n real points in a product with at most four values in each coordinate,
`Erdos101BoxBound.four_letter_bound` proves (n + 2 t)^2 ≤ n^3 for the
number t of collinear four-element subsets. Both the dimension and the
spacings of the coordinate values are arbitrary. An incidence-preserving
plane image is automatically free of five collinear points.
`Erdos101BoxPlane.four_line_bound` gives the same estimate in the exact
line-counting convention of Erdős problem 101.

The proof orders each collinear quadruple along its line. In each
coordinate the resulting word is constant, increasing through the four
letters, or decreasing through them. A binary encoding embeds all
these words into triples whose three pair projections have at most n
members each. Each point supplies a constant word and each four-point
line supplies two nonconstant words.

For any predetermined finite set of real slopes D, every planar no-five
configuration has an incidence-preserving family of ternary copies.
The union has 3^|D| times the original point count and four-point-line
count. Every point is in a full three-term arithmetic progression in
each prescribed direction, with one common step per direction.
`Erdos101PrescribedCover.gap_iff` proves that the estimate restricted to
such configurations is equivalent to the original conjecture.
-/

noncomputable section
namespace Erdos101ProductPlane
open EuclideanGeometry Finset
open scoped Classical
abbrev Line := AffineSubspace ℝ ℝ²
def determined (S : Finset ℝ²) : Finset Line := S.offDiag.image (fun e => line[ℝ,e.1,e.2])
def incident (S : Finset ℝ²) (L : Line) := S.filter (fun p => p∈L)
def mult (S : Finset ℝ²) (L : Line) := (incident S L).card

theorem mem_determined {S : Finset ℝ²} {L : Line} :
    L∈determined S ↔ ∃ a∈S, ∃ b∈S, a≠b ∧ line[ℝ,a,b]=L := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,eq⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp hab
    exact ⟨a,ha,b,hb,ne,eq⟩
  · rintro ⟨a,ha,b,hb,ne,eq⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,eq⟩

theorem unique_line {S : Finset ℝ²} {L : Line} (hL : L∈determined S) {p q : ℝ²}
    (hp : p∈L) (hq : q∈L) (ne : p≠q) : line[ℝ,p,q]=L := by
  obtain ⟨_,_,_,_,_,rfl⟩ := mem_determined.mp hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq ne

def count (S : Finset ℝ²) (k : ℕ) := ((determined S).filter (fun L => mult S L=k)).card

theorem count_eq (S : Finset ℝ²) (k : ℕ) : count S k=(linesWithPointsFor k (S : Set ℝ²)).ncard := by
  have eq : (↑((determined S).filter (fun L => mult S L=k)) : Set Line)=linesWithPointsFor k (S : Set ℝ²) := by
    ext L
    have coe : (incident S L : Set ℝ²)=(L : Set ℝ²) ∩ S := by ext p; simp [incident,and_comm]
    simp only [Finset.mem_coe,Finset.mem_filter,mem_determined,linesWithPointsFor,Set.mem_ofPred_eq,
      mult,← Set.ncard_coe_finset,coe]
    simp [exists_prop]
  rw [← eq,Set.ncard_coe_finset,count]


theorem capped {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) {a b : ℝ²} :
    mult S (line[ℝ,a,b]) ≤ 4 := by
  by_contra! h
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq (show 5 ≤ (incident S (line[ℝ,a,b])).card from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using size)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hp)).2
  exact ⟨t,ht.symm⟩

def four (S : Finset ℝ²) := (determined S).filter (fun L => mult S L=4)
theorem four_card (S : Finset ℝ²) : (four S).card=(linesWithPointsFor 4 (S : Set ℝ²)).ncard := count_eq S 4

theorem four_le_square (S : Finset ℝ²) : (four S).card ≤ S.card^2 := by
  calc _ ≤ (determined S).card := card_le_card (filter_subset ..)
       _ ≤ S.offDiag.card := card_image_le
       _ ≤ _ := by rw [offDiag_card,pow_two]; exact Nat.sub_le ..

def level (k : ℝ) (z : ℝ²) := z 1-k*z 0
def fiber (Q : Finset ℝ²) (d : ℝ) (z : ℝ²) := Q.filter (fun w => level d w=level d z)

end Erdos101ProductPlane

/- Counting collinear subsets under a finite incidence-preserving map. -/
noncomputable section
namespace Erdos101ProductBlocks
open EuclideanGeometry Erdos101ProductPlane Finset
open scoped Classical
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def blocks (k : ℕ) (S : Finset V) : Finset (Finset V) := (S.powersetCard k).filter (fun t : Finset V => Collinear ℝ (t : Set V))

@[simp] theorem mem_blocks {k : ℕ} {S T : Finset V} : T∈blocks k S ↔ T⊆S ∧ T.card=k ∧ Collinear ℝ (T : Set V) := by
  simp [blocks,and_assoc]

theorem line_collinear {T : Finset V} {a b : V} (h : ∀p∈T,p∈line[ℝ,a,b]) : Collinear ℝ (T : Set V) := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩; intro p hp
  obtain ⟨t,ht⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h p hp); exact ⟨t,ht.symm⟩

def preserves (S : Finset V) (g : V → W) := Set.InjOn g (S : Set V) ∧
  ∀a∈S,∀b∈S,∀z∈S,a≠b → (g z∈line[ℝ,g a,g b] ↔ z∈line[ℝ,a,b])

theorem maps_line (f : V →ₗ[ℝ] W) {a b p : V} (h : p∈line[ℝ,a,b]) : f p∈line[ℝ,f a,f b] := by
  obtain ⟨t,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,?_⟩; simp [AffineMap.lineMap_apply_module]

theorem collinear_image {S U : Finset V} {g : V → W} (ok : preserves S g) (us : U⊆S) (two : 1<U.card) :
    Collinear ℝ (U.image g : Set W) ↔ Collinear ℝ (U : Set V) := by
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp two
  have ab : g a≠g b := fun e => ne (ok.1 (us ha) (us hb) e)
  have ga := mem_image_of_mem g ha; have gb := mem_image_of_mem g hb
  constructor
  · intro c; apply line_collinear (a:=a) (b:=b); intro x hx
    exact (ok.2 a (us ha) b (us hb) x (us hx) ne).mp (c.mem_affineSpan_of_mem_of_ne ga gb (mem_image_of_mem _ hx) ab)
  · intro c; apply line_collinear (a:=g a) (b:=g b); intro z hz
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    exact (ok.2 a (us ha) b (us hb) x (us hx) ne).mpr (c.mem_affineSpan_of_mem_of_ne ha hb hx ne)

theorem map_count {S : Finset V} {g : V → W} (ok : preserves S g) {k : ℕ} (two : 1<k) :
    (blocks k (S.image g)).card=(blocks k S).card := by
  have eq : blocks k (S.image g)=(blocks k S).image (Finset.image g) := by
    ext t; constructor
    · intro ht; obtain ⟨ts,sz,col⟩:=mem_blocks.mp ht
      let U:=S.filter (fun x => g x∈t)
      have us : U⊆S := filter_subset ..
      have image : U.image g=t := by
        ext p; constructor
        · intro hp; obtain ⟨x,hx,rfl⟩:=mem_image.mp hp; exact (mem_filter.mp hx).2
        · intro hp; obtain ⟨x,xs,rfl⟩:=mem_image.mp (ts hp); exact mem_image_of_mem _ (mem_filter.mpr ⟨xs,hp⟩)
      have size : U.card=k := (card_image_of_injOn (s:=U) (ok.1.mono (coe_subset.mpr us))).symm.trans ((congrArg card image).trans sz)
      exact mem_image.mpr ⟨U,mem_blocks.mpr ⟨us,size,(collinear_image ok us (size ▸ two)).mp (image ▸ col)⟩,image⟩
    · intro ht; obtain ⟨U,hu,rfl⟩:=mem_image.mp ht; obtain ⟨us,sz,col⟩:=mem_blocks.mp hu
      exact mem_blocks.mpr ⟨image_subset_image us,(card_image_of_injOn (ok.1.mono (coe_subset.mpr us))).trans sz,
        (collinear_image ok us (sz ▸ two)).mpr col⟩
  rw [eq]; apply card_image_of_injOn
  exact (image_injOn_powerset_of_injOn ok.1).mono (fun _ hu => mem_powerset.mpr (mem_blocks.mp hu).1)

/-- Changing the decidable equality used for the target image leaves its count unchanged. -/
theorem map_count_inst [dW : DecidableEq W] {S : Finset V} {g : V → W} (ok : preserves S g) {k : ℕ} (two : 1<k) :
    (blocks k (S.image g)).card=(blocks k S).card := by
  have eq : dW=Classical.decEq W := Subsingleton.elim _ _
  subst dW; exact map_count ok two

theorem empty_five (S : Finset ℝ²) : (blocks 5 S).card=0 ↔ NonCollinearFor 5 (S : Set ℝ²) := by
  rw [card_eq_zero]; constructor
  · intro emp A sub fin size col
    have h : fin.toFinset∈blocks 5 S := mem_blocks.mpr ⟨fun x hx => sub (fin.mem_toFinset.mp hx),
      (Set.ncard_eq_toFinset_card A fin).symm.trans size,by simpa only [fin.coe_toFinset] using col⟩
    simp [emp] at h
  · intro cap; apply eq_empty_iff_forall_notMem.mpr; intro t ht; obtain ⟨ts,sz,col⟩:=mem_blocks.mp ht
    exact cap (t : Set ℝ²) (coe_subset.mpr ts) t.finite_toSet (by simpa using sz) col

theorem actual_four (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (blocks 4 S).card=(linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  rw [←four_card]
  have e : blocks 4 S=(four S).image (incident S) := by
    ext t; constructor
    · intro ht; obtain ⟨ts,sz,col⟩:=mem_blocks.mp ht
      obtain ⟨a,at',b,bt,ab⟩:=one_lt_card.mp (show 1<t.card by omega)
      let L:=line[ℝ,a,b]
      have led : L∈determined S := mem_determined.mpr ⟨a,ts at',b,ts bt,ab,rfl⟩
      have sub : t⊆incident S L := fun x hx => mem_filter.mpr ⟨ts hx,col.mem_affineSpan_of_mem_of_ne at' bt hx ab⟩
      have le : (incident S L).card≤4 := capped cap
      have equal := eq_of_subset_of_card_le sub (le.trans_eq sz.symm)
      exact mem_image.mpr ⟨L,mem_filter.mpr ⟨led,(congrArg card equal).symm.trans sz⟩,equal.symm⟩
    · intro ht; obtain ⟨L,hl,rfl⟩:=mem_image.mp ht; obtain ⟨proper,sz⟩:=mem_filter.mp hl
      obtain ⟨a,_,b,_,_,rfl⟩:=mem_determined.mp proper
      exact mem_blocks.mpr ⟨filter_subset ..,sz,line_collinear (fun _ h => (mem_filter.mp h).2)⟩
  rw [e]; apply card_image_of_injOn
  intro L hl K hk eq
  have proper:= (mem_filter.mp hl).1; have size : (incident S L).card=4 := (mem_filter.mp hl).2
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp (show 1<(incident S L).card by omega)
  exact (unique_line proper (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne).symm.trans
    (unique_line (mem_filter.mp hk).1 (mem_filter.mp (eq ▸ ha)).2 (mem_filter.mp (eq ▸ hb)).2 ne)

end Erdos101ProductBlocks

/- A generic projection can assign any pairwise distinct prescribed slopes to the coordinate axes. -/
noncomputable section
namespace Erdos101DirectionalProjection
open EuclideanGeometry Erdos101ProductPlane Finset MvPolynomial
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Vec (I : Type*) := I → ℝ

def dot (t x : Vec I) := ∑ i,x i*t i

def proj (d t : Vec I) : Vec I →ₗ[ℝ] ℝ² where
  toFun x := !₂[dot t x,dot t (fun i => d i*x i)]
  map_add' x y := by ext k; fin_cases k <;> simp [dot,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    ext k; fin_cases k <;> simp [dot,mul_assoc,mul_left_comm,Finset.mul_sum]

def det2 (x y : ℝ²) := x 0*y 1-x 1*y 0

def proportional (x y : Vec I) := ∀i j,x i*y j=x j*y i

private def linPoly (x : Vec I) : MvPolynomial I ℝ := ∑ i,C (x i)*X i
private def detPoly (d x y : Vec I) := linPoly x*linPoly (fun i => d i*y i)-linPoly (fun i => d i*x i)*linPoly y

omit [DecidableEq I] in
@[simp] private theorem eval_lin (x t : Vec I) : eval t (linPoly x)=dot t x := by simp [linPoly,dot]
omit [DecidableEq I] in
@[simp] private theorem eval_det (d x y t : Vec I) : eval t (detPoly d x y)=det2 (proj d t x) (proj d t y) :=
  by simp [detPoly,det2,proj]

def unitAxis (i : I) : Vec I := fun j => if j=i then 1 else 0

@[simp] theorem dot_axis (i : I) (x : Vec I) : dot (unitAxis i) x=x i := by simp [dot,unitAxis,mul_ite]
omit [DecidableEq I] in
@[simp] theorem dot_add (t s x : Vec I) : dot (t+s) x=dot t x+dot s x := by simp [dot,mul_add,Finset.sum_add_distrib]

private theorem lin_ne {x : Vec I} (ne : x≠0) : linPoly x≠0 := by
  intro h; apply ne; funext i
  have e:=congrArg (eval (unitAxis i)) h; simpa using e

private theorem det_ne {d x y : Vec I} (distinct : Function.Injective d) (ind : ¬proportional x y) : detPoly d x y≠0 := by
  unfold proportional at ind; push Not at ind; obtain ⟨i,j,neq⟩:=ind
  have ij : i≠j := fun e => neq (by rw [e])
  have nz : d j-d i≠0 := sub_ne_zero.mpr (fun e => ij (distinct e).symm)
  intro vanish
  have e:=congrArg (eval (unitAxis i+unitAxis j)) vanish
  simp [det2,proj] at e
  apply (mul_ne_zero nz (sub_ne_zero.mpr neq)); linear_combination e

omit [Fintype I] [DecidableEq I] in
private theorem avoid (P : Finset (MvPolynomial I ℝ)) (nz : ∀p∈P,p≠0) : ∃t : Vec I,∀p∈P,eval t p≠0 := by
  have product : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr nz
  have exists' : ∃t : Vec I,eval t (∏p∈P,p)≠0 := by
    by_contra! all; apply product; apply MvPolynomial.funext; intro t; simpa using all t
  obtain ⟨t,ok⟩:=exists'; rw [map_prod] at ok; exact ⟨t,prod_ne_zero_iff.mp ok⟩

/-- One choice of axis scales preserves independent pairs of vectors in
any prescribed finite collection. Every specified nonzero vector also
has nonzero first image coordinate. -/
theorem generic (d : Vec I) (distinct : Function.Injective d) (W : Finset (Vec I)) :
    ∃t : Vec I, (∀x∈W,x≠0 → (proj d t x) 0≠0) ∧
      ∀x∈W,∀y∈W,¬proportional x y → det2 (proj d t x) (proj d t y)≠0 := by
  let A:=(W.erase 0).image linPoly
  let pairs:=(W ×ˢ W).filter (fun e => ¬proportional e.1 e.2)
  let B:=pairs.image (fun e => detPoly d e.1 e.2)
  have nz (p) (hp : p∈A∪B) : p≠0 := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp h; exact lin_ne (mem_erase.mp hx).1
    · obtain ⟨e,he,rfl⟩:=mem_image.mp h; exact det_ne distinct (mem_filter.mp he).2
  obtain ⟨t,ok⟩:=avoid (A∪B) nz
  refine ⟨t,?_,?_⟩
  · intro x hx nonzero
    have h:=ok _ (mem_union_left B (mem_image_of_mem linPoly (mem_erase.mpr ⟨nonzero,hx⟩)))
    simpa [proj] using h
  · intro x hx y hy ind
    have h:=ok _ (mem_union_right A (mem_image_of_mem _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ind⟩ : (x,y)∈pairs)))
    simpa [B] using h

def differences (S : Finset (Vec I)) := (S ×ˢ S).image (fun e => e.1-e.2)

def regular (d t : Vec I) (S : Finset (Vec I)) :=
  Set.InjOn (proj d t) (S : Set (Vec I)) ∧
  (∀x∈S,∀y∈S,∀z∈S,x≠y → proj d t z∈line[ℝ,proj d t x,proj d t y] → z∈line[ℝ,x,y]) ∧
  ∀i,∀x∈S,∀y∈S,Erdos101ProductPlane.level (d i) (proj d t x)=Erdos101ProductPlane.level (d i) (proj d t y) ↔
    ∀j,j≠i → x j=y j

omit [DecidableEq I] in
private theorem proportional_line {x y z : Vec I} (xy : x≠y) (h : proportional (y-x) (z-x)) : z∈line[ℝ,x,y] := by
  have some : ∃i,y i-x i≠0 := by by_contra! eq; apply xy; funext i; exact (sub_eq_zero.mp (eq i)).symm
  obtain ⟨i,hi⟩:=some
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(z i-x i)/(y i-x i),?_⟩
  funext j; simp [AffineMap.lineMap_apply_module]; field_simp [hi]
  have prod:=h i j; simp only [Pi.sub_apply] at prod; linear_combination -prod

private theorem zero_det_of_line {x y z : ℝ²} (h : z∈line[ℝ,x,y]) : det2 (y-x) (z-x)=0 := by
  obtain ⟨s,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp [det2,AffineMap.lineMap_apply_module]; ring

@[simp] theorem proj_axis (d t : Vec I) (i : I) : proj d t (unitAxis i)=!₂[t i,d i*t i] := by
  ext j; fin_cases j <;> simp [proj,dot,unitAxis,ite_mul,mul_ite]

/-- The image reflects all collinear triples and the directions are exact:
a pair of image points shares coordinate slope i precisely when its
preimages agree in every coordinate except possibly i. -/
theorem regular_exists (d : Vec I) (distinct : Function.Injective d) (S : Finset (Vec I)) :
    ∃t,(∀i,t i≠0) ∧ regular d t S := by
  let W:=differences S ∪ univ.image unitAxis
  obtain ⟨t,xnz,ind⟩:=generic d distinct W
  have diff {x y} (hx : x∈S) (hy : y∈S) : x-y∈W := mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  have ax (i : I) : unitAxis i∈W := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  refine ⟨t,?_,?_,?_,?_⟩
  · intro i; have ne : unitAxis i≠0 := by intro h; have z:=congrFun h i; simp [unitAxis] at z
    simpa [proj_axis] using xnz _ (ax i) ne
  · intro x hx y hy he; by_contra ne
    apply xnz _ (diff hx hy) (sub_ne_zero.mpr ne); rw [map_sub,he,sub_self]; rfl
  · intro x hx y hy z hz ne line
    apply proportional_line ne; by_contra fail
    apply ind _ (diff hy hx) _ (diff hz hx) fail
    simpa only [map_sub] using zero_det_of_line line
  · intro i x hx y hy; constructor
    · intro eq
      have prop : proportional (unitAxis i) (x-y) := by
        by_contra fail; apply ind _ (ax i) _ (diff hx hy) fail
        rw [proj_axis,map_sub]; dsimp [det2,Erdos101ProductPlane.level] at *
        linear_combination t i * eq
      intro j ne; have h:=prop i j; exact sub_eq_zero.mp (by simpa [unitAxis,ne] using h)
    · intro same
      have e : x-y=(x i-y i) • unitAxis i := by
        funext j; by_cases h : j=i
        · subst j; simp [unitAxis]
        · simp [unitAxis,h,same j h]
      have he:=congrArg (proj d t) e; rw [map_sub,map_smul,proj_axis] at he
      have h0:=congrArg (fun p : ℝ² => p 0) he; have h1:=congrArg (fun p : ℝ² => p 1) he
      dsimp [Erdos101ProductPlane.level] at *; linear_combination h1-d i*h0

end Erdos101DirectionalProjection

/- In a product with ternary coordinates, four collinear points agree in every ternary coordinate. -/
noncomputable section
namespace Erdos101DigitCopies
open EuclideanGeometry Erdos101DirectionalProjection Erdos101ProductBlocks Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Index (I : Type*) := Fin 2 ⊕ I
abbrev Digits (I : Type*) := I → Fin 3

def lift (p : ℝ²) (s : Digits I) : Vec (Index I) := Sum.elim (fun j => p j) (fun j => (s j).val)

omit [Fintype I] [DecidableEq I] in
theorem lift_inj : Function.Injective (fun e : ℝ² × Digits I => lift e.1 e.2) := by
  rintro ⟨p,s⟩ ⟨q,t⟩ eq; apply Prod.ext
  · ext j; exact congrFun eq (.inl j)
  · funext j; apply Fin.ext; have e:=congrFun eq (.inr j); change ((s j).val:ℝ)=(t j).val at e; exact_mod_cast e

def full (S : Finset ℝ²) (I : Type*) [Fintype I] [DecidableEq I] : Finset (Vec (Index I)) :=
  (S ×ˢ (univ : Finset (Digits I))).image (fun e => lift e.1 e.2)

def copy (S : Finset ℝ²) (s : Digits I) := S.image (fun p => lift p s)

@[simp] theorem full_card (S : Finset ℝ²) : (full S I).card=3^(Fintype.card I)*S.card := by
  simp [full,card_image_of_injective _ lift_inj,Nat.mul_comm]

theorem mem_full {S : Finset ℝ²} {x : Vec (Index I)} : x∈full S I ↔ ∃p∈S,∃s : Digits I,lift p s=x := by
  constructor
  · rintro h; obtain ⟨⟨p,s⟩,he,rfl⟩:=mem_image.mp h; exact ⟨p,(mem_product.mp he).1,s,rfl⟩
  · rintro ⟨p,hp,s,rfl⟩; exact mem_image.mpr ⟨(p,s),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩

omit [Fintype I] [DecidableEq I] in
private theorem copy_map (S : Finset ℝ²) (s : Digits I) : preserves S (fun p => lift p s) := by
  refine ⟨fun x _ y _ e => by ext i; exact congrFun e (.inl i),?_⟩
  intro x _ y _ z _ _
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
  · rintro ⟨u,h⟩; refine ⟨u,?_⟩; ext i
    simpa [lift,AffineMap.lineMap_apply_module] using congrFun h (.inl i)
  · rintro ⟨u,h⟩; refine ⟨u,?_⟩; funext j; cases j with
    | inl i => simpa [lift,AffineMap.lineMap_apply_module] using congrArg (fun p : ℝ² => p i) h
    | inr i => simp [lift,AffineMap.lineMap_apply_module]; ring

/-- A coordinate that varies on a collinear set is injective there. -/
theorem coord_inj {J : Type*} {T : Finset (Vec J)} (col : Collinear ℝ (T : Set (Vec J))) {i : J}
    {a b : Vec J} (ha : a∈T) (hb : b∈T) (diff : a i≠b i) : Set.InjOn (fun x : Vec J => x i) (T : Set (Vec J)) := by
  have ne : a≠b := fun h => diff (congrFun h i)
  intro p hp q hq eq
  obtain ⟨u,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (col.mem_affineSpan_of_mem_of_ne ha hb hp ne)
  obtain ⟨v,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (col.mem_affineSpan_of_mem_of_ne ha hb hq ne)
  simp [AffineMap.lineMap_apply_module] at eq
  have zero : (u-v)*(b i-a i)=0 := by linear_combination eq
  rw [sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr diff.symm))]

private theorem one_copy {S : Finset ℝ²} {T : Finset (Vec (Index I))} {k : ℕ} (four : 4≤k)
    (ht : T∈blocks k (full S I)) : ∃s : Digits I,T⊆copy S s := by
  obtain ⟨ts,size,col⟩:=mem_blocks.mp ht
  obtain ⟨a,ha⟩:=card_pos.mp (show 0<T.card by omega)
  obtain ⟨p,_,s,rep⟩:=mem_full.mp (ts ha)
  refine ⟨s,?_⟩; intro b hb; obtain ⟨q,hq,t,rep'⟩:=mem_full.mp (ts hb)
  have same : s=t := by
    funext i; by_contra ne
    have diff : a (.inr i)≠b (.inr i) := by
      rw [←rep,←rep']; change ((s i).val:ℝ)≠(t i).val; exact_mod_cast (fun e => ne (Fin.ext e) : (s i).val≠(t i).val)
    let f (x : Vec (Index I)) := x (.inr i)
    have inj := coord_inj col ha hb diff
    let A:=(univ : Finset (Fin 3)).image (fun j => (j.val:ℝ))
    have sub : T.image f ⊆ A := by
      intro z hz; obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
      obtain ⟨w,_,v,rfl⟩:=mem_full.mp (ts hx)
      exact mem_image.mpr ⟨v i,mem_univ _,rfl⟩
    have lo:=card_le_card sub; have eq : (T.image f).card=T.card:=card_image_of_injOn inj
    have hi : A.card≤3 := card_image_le.trans (by simp); omega
  exact mem_image.mpr ⟨q,hq,same ▸ rep'⟩

private theorem blocks_union (S : Finset ℝ²) {k : ℕ} (four : 4≤k) :
    blocks k (full S I)=univ.biUnion (fun s : Digits I => blocks k (copy S s)) := by
  ext U; constructor
  · intro h; obtain ⟨s,us⟩:=one_copy four h; obtain ⟨_,size,col⟩:=mem_blocks.mp h
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_blocks.mpr ⟨us,size,col⟩⟩
  · intro h; obtain ⟨s,_,hu⟩:=mem_biUnion.mp h
    change U∈blocks k (copy S s) at hu
    obtain ⟨us,size,col⟩:=mem_blocks.mp hu
    refine mem_blocks.mpr ⟨us.trans ?_,size,col⟩; intro x hx
    obtain ⟨p,ps,rfl⟩:=mem_image.mp hx; exact mem_full.mpr ⟨p,ps,s,rfl⟩

private theorem blocks_disjoint (S : Finset ℝ²) {k : ℕ} (four : 4≤k) :
    (↑(univ : Finset (Digits I)) : Set (Digits I)).PairwiseDisjoint (fun s => blocks k (copy S s)) := by
  intro s _ t _ ne; apply disjoint_left.mpr; intro U hs ht
  change U∈blocks k (copy S s) at hs; change U∈blocks k (copy S t) at ht
  obtain ⟨us,sz,_⟩:=mem_blocks.mp hs; obtain ⟨ut,_,_⟩:=mem_blocks.mp ht
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
  obtain ⟨p,_,ep⟩:=mem_image.mp (us hx); obtain ⟨q,_,eq⟩:=mem_image.mp (ut hx)
  have e : (p,s)=(q,t) := @lift_inj I (p,s) (q,t) (ep.trans eq.symm)
  exact ne (congrArg Prod.snd e)

/-- The number of collinear k-subsets multiplies by exactly 3^r, for
every k at least four. This includes the five-point cap. -/
theorem full_blocks (S : Finset ℝ²) {k : ℕ} (four : 4≤k) :
    (blocks k (full S I)).card=3^(Fintype.card I)*(blocks k S).card := by
  have hk : 1<k := by omega
  have same (s : Digits I) : (blocks k (copy S s)).card=(blocks k S).card := by
    unfold copy
    exact map_count_inst (S:=S) (g:=fun p => lift p s) (copy_map S s) hk
  rw [blocks_union (I:=I) S four,card_biUnion (blocks_disjoint (I:=I) S four)]
  simp only [same,sum_const,card_univ,nsmul_eq_mul,Digits,Fintype.card_fun,Fintype.card_fin,Nat.cast_id]

end Erdos101DigitCopies

/- A finite Loomis–Whitney inequality for three pair projections. -/
noncomputable section
namespace Erdos101BoxTriangles
open Finset
open scoped Classical

variable {X Y Z : Type*}
def xy (t : X×Y×Z) := (t.1,t.2.1)
def xz (t : X×Y×Z) := (t.1,t.2.2)
def yz (t : X×Y×Z) := (t.2.1,t.2.2)

/-- The square of the number of triples is at most the product of the
sizes of their three pair projections. -/
theorem projection_bound (T : Finset (X×Y×Z)) (A : Finset (X×Y)) (B : Finset (X×Z)) (C : Finset (Y×Z))
    (a : ∀t∈T,xy t∈A) (b : ∀t∈T,xz t∈B) (c : ∀t∈T,yz t∈C) : T.card^2≤A.card*B.card*C.card := by
  let F (p : X×Y) := T.filter (fun t => xy t=p)
  let G (p : X×Y) := (B ×ˢ C).filter (fun s => (s.1.1,s.2.1)=p)
  have local' (p : X×Y) : (F p).card^2≤(G p).card := by
    let tag (t : (X×Y×Z)×(X×Y×Z)) := (xz t.1,yz t.2)
    have inj : Set.InjOn tag (↑(F p ×ˢ F p) : Set ((X×Y×Z)×(X×Y×Z))) := by
      rintro ⟨t,u⟩ ht ⟨v,w⟩ hv e
      obtain ⟨ft,fu⟩:=mem_product.mp ht; obtain ⟨fv,fw⟩:=mem_product.mp hv
      have tv := (mem_filter.mp ft).2.trans (mem_filter.mp fv).2.symm
      have uw := (mem_filter.mp fu).2.trans (mem_filter.mp fw).2.symm
      have e1:=congrArg Prod.fst e; have e2:=congrArg Prod.snd e
      exact Prod.ext (Prod.ext (congrArg (fun p : X×Y => p.1) tv) (Prod.ext (congrArg (fun p : X×Y => p.2) tv) (congrArg (fun p : X×Z => p.2) e1)))
        (Prod.ext (congrArg (fun p : X×Y => p.1) uw) (Prod.ext (congrArg (fun p : X×Y => p.2) uw) (congrArg (fun p : Y×Z => p.2) e2)))
    have sub : (F p ×ˢ F p).image tag ⊆ G p := by
      intro v hv; obtain ⟨⟨x,y⟩,hh,rfl⟩:=mem_image.mp hv; obtain ⟨hx,hy⟩:=mem_product.mp hh
      obtain ⟨xt,ex⟩:=mem_filter.mp hx; obtain ⟨yt,ey⟩:=mem_filter.mp hy
      obtain ⟨px,py⟩:=p
      change (x.1,x.2.1)=(px,py) at ex
      change (y.1,y.2.1)=(px,py) at ey
      have xx:= (Prod.mk.inj ex).1
      have yy:= (Prod.mk.inj ey).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨b x xt,c y yt⟩,congrArg₂ Prod.mk xx yy⟩
    have h:=card_le_card sub; rwa [card_image_of_injOn inj,card_product,←pow_two] at h
  have count : T.card=∑p∈A,(F p).card := card_eq_sum_card_fiberwise a
  have all : (∑p∈A,(G p).card) ≤ B.card*C.card := by
    dsimp only [G]; rw [sum_card_fiberwise_eq_card_filter,←card_product]
    exact card_le_card (filter_subset ..)
  have sq := sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun p => (F p).card)
  rw [←count] at sq
  rw [Nat.mul_assoc]; exact sq.trans (Nat.mul_le_mul_left A.card ((sum_le_sum (fun p _ => local' p)).trans all))

end Erdos101BoxTriangles

/- Counting coordinatewise constant, increasing, or decreasing four-letter words. -/
noncomputable section
namespace Erdos101BoxWords
open Finset Erdos101BoxTriangles
open scoped Classical

abbrev Word (I : Type*) := I → Fin 4
abbrev Bits (I : Type*) := I → Fin 2

def state (s : Fin 6) (j : Fin 4) : Fin 4 :=
  if h : s.val<4 then ⟨s.val,h⟩ else if s=4 then j else Fin.rev j

def low (a : Fin 4) : Fin 2 := if a=1 ∨ a=2 then 1 else 0
def high (a : Fin 4) : Fin 2 := if 2≤a then 1 else 0
def parity (a : Fin 4) : Fin 2 := low a+high a

private def code (s : Fin 6) : Fin 2 × Fin 2 × Fin 2 :=
  (low (state s 0),high (state s 0),parity (state s 1))

private theorem code_inj : Function.Injective code := by decide

private theorem state_projections : ∀s : Fin 6,
    low (state s 3)=low (state s 0) ∧ parity (state s 3)=parity (state s 1) ∧
      high (state s 1)=high (state s 0) := by decide

def chains {I : Type*} [Fintype I] (U : Finset (Word I)) : Finset (Fin 4 → Word I) :=
  univ.filter (fun f => (∀j,f j∈U) ∧ ∀i,∃s : Fin 6, ∀j,f j i=state s j)

variable {I : Type*} [Fintype I]

theorem mem_chains {U : Finset (Word I)} {f : Fin 4→Word I} :
    f∈chains U ↔ (∀j,f j∈U) ∧ ∀i,∃s : Fin 6,∀j,f j i=state s j := by simp [chains]

private def tag (f : Fin 4→Word I) : Bits I × Bits I × Bits I :=
  (low ∘ f 0, high ∘ f 0, parity ∘ f 1)

private theorem tag_injective (U : Finset (Word I)) : Set.InjOn tag (chains U : Set (Fin 4→Word I)) := by
  intro f hf g hg eq; funext j i
  obtain ⟨s,es⟩:=(mem_chains.mp hf).2 i
  obtain ⟨t,et⟩:=(mem_chains.mp hg).2 i
  have ec:=congrArg (fun p : Bits I × Bits I × Bits I => (p.1 i,p.2.1 i,p.2.2 i)) eq
  change (low (f 0 i),high (f 0 i),parity (f 1 i))=(low (g 0 i),high (g 0 i),parity (g 1 i)) at ec
  rw [es,es,et,et] at ec
  have st:=code_inj (show code s=code t from ec)
  rw [es,et,st]

/-- There are at most n^(3/2) ordered chains in any subset of any finite
product of four-letter alphabets, with arbitrary dimension. -/
theorem chains_sq (U : Finset (Word I)) : (chains U).card^2≤U.card^3 := by
  let A:=U.image (fun x => (low ∘ x,high ∘ x))
  let B:=U.image (fun x => (low ∘ x,parity ∘ x))
  let C:=U.image (fun x => (high ∘ x,parity ∘ x))
  let T:=(chains U).image tag
  have ax (t) (ht : t∈T) : xy t∈A := by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp ht
    exact mem_image.mpr ⟨f 0,(mem_chains.mp hf).1 _,rfl⟩
  have bx (t) (ht : t∈T) : xz t∈B := by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp ht
    refine mem_image.mpr ⟨f 3,(mem_chains.mp hf).1 _,Prod.ext ?_ ?_⟩
    · funext i; obtain ⟨s,es⟩:=(mem_chains.mp hf).2 i
      change low (f 3 i)=low (f 0 i); rw [es,es]; exact (state_projections s).1
    · funext i; obtain ⟨s,es⟩:=(mem_chains.mp hf).2 i
      change parity (f 3 i)=parity (f 1 i); rw [es,es]; exact (state_projections s).2.1
  have cx (t) (ht : t∈T) : yz t∈C := by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp ht
    refine mem_image.mpr ⟨f 1,(mem_chains.mp hf).1 _,Prod.ext ?_ rfl⟩
    funext i; obtain ⟨s,es⟩:=(mem_chains.mp hf).2 i
    change high (f 1 i)=high (f 0 i); rw [es,es]; exact (state_projections s).2.2
  have h:=projection_bound T A B C ax bx cx
  have eq:T.card=(chains U).card := card_image_of_injOn (tag_injective U)
  rw [eq] at h
  have ha:A.card≤U.card:=card_image_le; have hb:B.card≤U.card:=card_image_le; have hc:C.card≤U.card:=card_image_le
  exact h.trans (by simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)

end Erdos101BoxWords

/- Ordering a collinear real four-point set gives a four-letter chain. -/
noncomputable section
namespace Erdos101BoxGeometry
open Finset Erdos101ProductBlocks Erdos101BoxWords
open scoped Classical
variable {I : Type*} [Fintype I]
abbrev Space (I : Type*) := I→ℝ

def place (H : I→Fin 4 ↪o ℝ) (w : Word I) : Space I := fun i => H i (w i)

private theorem increasing_word : ∀w : Fin 4→Fin 4, (∀j k,j<k → w j<w k) → ∀j,w j=j := by
  intro w h j
  have e:=h 0 1 (by decide); have f:=h 1 2 (by decide); have g:=h 2 3 (by decide)
  fin_cases j
  · change w 0=0; apply Fin.ext; change (w 0).val=0; omega
  · change w 1=1; apply Fin.ext; change (w 1).val=1; omega
  · change w 2=2; apply Fin.ext; change (w 2).val=2; omega
  · change w 3=3; apply Fin.ext; change (w 3).val=3; omega
private theorem decreasing_word : ∀w : Fin 4→Fin 4, (∀j k,j<k → w k<w j) → ∀j,w j=Fin.rev j := by
  intro w h j
  have e:=h 0 1 (by decide); have f:=h 1 2 (by decide); have g:=h 2 3 (by decide)
  fin_cases j <;> apply Fin.ext <;> simp [Fin.rev] <;> omega

private theorem chain_state (e : Fin 4 ↪o ℝ) (w : Fin 4→Fin 4) (r : Fin 4→ℝ) (hr : StrictMono r)
    (a v : ℝ) (h : ∀j,e (w j)=r j*v+a) : ∃s : Fin 6,∀j,w j=state s j := by
  rcases lt_trichotomy v 0 with neg|zero|pos
  · refine ⟨5,?_⟩
    have dec (j k : Fin 4) (lt : j<k) : w k<w j := by
      apply e.lt_iff_lt.mp; rw [h,h]; exact add_lt_add_left (mul_lt_mul_of_neg_right (hr lt) neg) _
    exact decreasing_word w dec
  · refine ⟨⟨(w 0).val,by omega⟩,?_⟩; intro j
    have eq : w j=w 0 := e.injective (by rw [h,h,zero]; ring)
    simpa [state,(w 0).isLt] using eq
  · refine ⟨4,?_⟩
    have inc (j k : Fin 4) (lt : j<k) : w j<w k := by
      apply e.lt_iff_lt.mp; rw [h,h]; exact add_lt_add_left (mul_lt_mul_of_pos_right (hr lt) pos) _
    exact increasing_word w inc

/-- Four collinear points with ordered four-letter coordinates admit a
word enumeration whose pattern is a state in every coordinate. -/
theorem geometric_chain (H : I→Fin 4 ↪o ℝ) (S : Finset (Space I)) (enc : Space I→Word I)
    (realize : ∀x∈S,place H (enc x)=x) (T : Finset (Space I)) (ht : T∈blocks 4 S) :
    ∃f∈chains (S.image enc), univ.image (place H ∘ f)=T ∧ Function.Injective f := by
  obtain ⟨ts,sz,col⟩:=mem_blocks.mp ht
  obtain ⟨a,v,repr⟩:=(collinear_iff_exists_forall_eq_smul_vadd _).mp col
  choose t ht' using (fun x : T => repr x.val x.property)
  have inj : Function.Injective t := by
    intro x y e; apply Subtype.ext
    exact (ht' x).trans ((congrArg (fun z : ℝ => z • v +ᵥ a) e).trans (ht' y).symm)
  let R:=(univ : Finset T).image t
  have nR : R.card=4 := by simp [R,card_image_of_injective _ inj,sz]
  let ord:=R.orderIsoOfFin nR
  let r (j : Fin 4) : ℝ := (ord j).val
  have hr : StrictMono r := fun _ _ h => ord.strictMono h
  have pre (j : Fin 4) : ∃x : T,t x=r j := by
    obtain ⟨x,_,e⟩:=mem_image.mp (ord j).property; exact ⟨x,e⟩
  choose x hx using pre
  have ix : Function.Injective x := by
    intro j k e; exact hr.injective ((hx j).symm.trans ((congrArg t e).trans (hx k)))
  let f (j : Fin 4) := enc (x j).val
  have real' (j : Fin 4) : place H (f j)=(x j).val := realize _ (ts (x j).property)
  have value (j : Fin 4) (i : I) : H i (f j i)=r j*v i+a i := by
    have e:=congrFun ((real' j).trans (ht' (x j))) i
    simpa [place,hx j] using e
  have injval : Function.Injective (fun j : Fin 4 => (x j).val) := Subtype.val_injective.comp ix
  refine ⟨f,mem_chains.mpr ⟨fun j => mem_image_of_mem enc (ts (x j).property),fun i =>
    chain_state (H i) (fun j => f j i) r hr (a i) (v i) (fun j => value j i)⟩,?_,?_⟩
  · have ef : place H ∘ f=(fun j : Fin 4 => (x j).val) := funext real'
    rw [ef]; apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨j,_,rfl⟩:=mem_image.mp hy; exact (x j).property
    · rw [card_image_of_injective _ injval,sz]; simp
  · intro j k e; exact injval ((real' j).symm.trans ((congrArg (place H) e).trans (real' k)))

end Erdos101BoxGeometry

/- A dimension-free bound on the number of four-point lines in four-letter products. -/
noncomputable section
namespace Erdos101BoxBound
open Finset Erdos101ProductBlocks Erdos101BoxWords Erdos101BoxGeometry
open scoped Classical
variable {I : Type*} [Fintype I]

private theorem reverse_states : ∀s : Fin 6,∃t : Fin 6,∀j : Fin 4,state s (Fin.rev j)=state t j := by decide

private theorem reverse_mem {U : Finset (Word I)} {f : Fin 4→Word I} (hf : f∈chains U) :
    (f ∘ Fin.rev)∈chains U := by
  obtain ⟨inside,pattern⟩:=mem_chains.mp hf
  refine mem_chains.mpr ⟨fun j => inside _,?_⟩; intro i
  obtain ⟨s,h⟩:=pattern i; obtain ⟨t,rev⟩:=reverse_states s
  exact ⟨t,fun j => (h (Fin.rev j)).trans (rev j)⟩

private theorem constant_mem {U : Finset (Word I)} {w : Word I} (hw : w∈U) :
    (fun _ : Fin 4 => w)∈chains U := by
  refine mem_chains.mpr ⟨fun _ => hw,fun i => ⟨⟨(w i).val,by omega⟩,fun j => ?_⟩⟩
  simp [state,(w i).isLt]

private theorem reverse_image {X : Type*} [DecidableEq X] (g : Fin 4→X) : univ.image (g ∘ Fin.rev)=univ.image g := by
  ext x; constructor <;> intro hx
  · obtain ⟨j,_,rfl⟩:=mem_image.mp hx; exact mem_image_of_mem _ (mem_univ (Fin.rev j))
  · obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    exact mem_image.mpr ⟨Fin.rev j,mem_univ _,by simp⟩

private theorem represented_bound (H : I→Fin 4 ↪o ℝ) (S : Finset (Space I)) (enc : Space I→Word I)
    (realize : ∀x∈S,place H (enc x)=x) : (S.card+2*(blocks 4 S).card)^2≤S.card^3 := by
  let U:=S.image enc
  let A:=S.image (fun x => ({x} : Finset (Space I)))
  let B:=blocks 4 S
  let bag (f : Fin 4→Word I) := univ.image (place H ∘ f)
  let freq (b : Finset (Space I)) := ((chains U).filter (fun f => bag f=b)).card
  have singles (b) (hb : b∈A) : 1≤freq b := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hb
    apply card_pos.mpr; refine ⟨fun _ => enc x,mem_filter.mpr ⟨constant_mem (mem_image_of_mem _ hx),?_⟩⟩
    ext z; simp [bag,Function.comp_def,realize x hx,eq_comm]
  have four (b) (hb : b∈B) : 2≤freq b := by
    obtain ⟨f,hf,image,inj⟩:=geometric_chain H S enc realize b hb
    apply one_lt_card.mpr
    refine ⟨f,mem_filter.mpr ⟨hf,image⟩,f ∘ Fin.rev,mem_filter.mpr ⟨reverse_mem hf,?_⟩,?_⟩
    · exact (reverse_image (place H ∘ f)).trans image
    · intro eq
      have bad : (0 : Fin 4)=3 := inj (congrFun eq 0)
      exact (by decide : (0 : Fin 4)≠3) bad
  have dis : Disjoint A B := by
    apply disjoint_left.mpr; intro b ha hb
    obtain ⟨x,_,rfl⟩:=mem_image.mp ha; have h:=(mem_blocks.mp hb).2.1; simp at h
  have ac : A.card=S.card := card_image_of_injective _ (fun x y eq => singleton_injective eq)
  have cc : U.card=S.card := card_image_of_injOn (fun x hx y hy eq =>
    (realize x hx).symm.trans ((congrArg (place H) eq).trans (realize y hy)))
  have count : S.card+2*B.card≤(chains U).card := calc
    _ = (∑ _b∈A,1)+(∑ _b∈B,2) := by simp [ac,Nat.mul_comm]
    _ ≤ (∑ b∈A,freq b)+(∑ b∈B,freq b) := Nat.add_le_add (sum_le_sum singles) (sum_le_sum four)
    _ = ∑ b∈A∪B,freq b := (sum_union dis).symm
    _ = ((chains U).filter (fun f => bag f∈A∪B)).card := sum_card_fiberwise_eq_card_filter (chains U) (A∪B) bag
    _ ≤ (chains U).card := card_filter_le ..
  exact (Nat.pow_le_pow_left count 2).trans ((chains_sq U).trans_eq (congrArg (fun n : ℕ => n^3) cc))

/-- For any finite real point set with at most four values in each
coordinate, (n + 2 t)^2 is at most n^3, where t counts collinear
four-element subsets. The number of coordinates and their spacings are arbitrary. -/
theorem four_letter_bound (S : Finset (Space I))
    (four : ∀i,(S.image (fun x => x i)).card≤4) : (S.card+2*(blocks 4 S).card)^2≤S.card^3 := by
  choose A sub size using (fun i => Infinite.exists_superset_card_eq (S.image fun x => x i) 4 (four i))
  let ord (i : I) := (A i).orderIsoOfFin (size i)
  let H (i : I) : Fin 4 ↪o ℝ := (ord i).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let enc (x : Space I) (i : I) : Fin 4 := if h : x i∈A i then (ord i).symm ⟨x i,h⟩ else 0
  apply represented_bound H S enc
  intro x hx; funext i
  have inc:=sub i (mem_image_of_mem (fun x : Space I => x i) hx)
  simp [place,H,enc,inc]

end Erdos101BoxBound

/- The four-letter bound in the exact planar line-counting convention. -/
noncomputable section
namespace Erdos101BoxPlane
open EuclideanGeometry Erdos101BoxGeometry Erdos101BoxBound Erdos101ProductBlocks Finset
open scoped Classical
variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem no_five (S : Finset (Space I)) (four : ∀i,(S.image (fun x => x i)).card≤4) :
    (blocks 5 S).card=0 := by
  apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro T ht
  obtain ⟨ts,sz,col⟩:=mem_blocks.mp ht
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp (show 1<T.card by omega)
  obtain ⟨i,diff⟩:=Function.ne_iff.mp ne
  have inj:=Erdos101DigitCopies.coord_inj col ha hb diff
  have le:=(card_le_card (image_subset_image (f:=fun x : Space I => x i) ts)).trans (four i)
  rw [card_image_of_injOn inj,sz] at le; omega

/-- Every incidence-preserving plane image of an arbitrary subset of a
four-letter product is no-five and satisfies the square bound for the
official number of four-point lines. -/
theorem four_line_bound (S : Finset (Space I)) (g : Space I→ℝ²)
    (four : ∀i,(S.image (fun x => x i)).card≤4) (ok : preserves S g) :
    NonCollinearFor 5 ((S.image g) : Set ℝ²) ∧
      (S.card+2*(linesWithPointsFor 4 ((S.image g) : Set ℝ²)).ncard)^2≤S.card^3 := by
  have cap: NonCollinearFor 5 ((S.image g) : Set ℝ²) := (empty_five _).mp
    ((map_count_inst (k:=5) ok (by decide)).trans (no_five S four))
  refine ⟨cap,?_⟩
  rw [←actual_four _ cap,map_count_inst (k:=4) ok (by decide)]
  exact four_letter_bound S four

/-- Such images actually exist for every four-letter product set. -/
theorem realization (S : Finset (Space I)) (four : ∀i,(S.image (fun x => x i)).card≤4) :
    ∃g : Space I →ₗ[ℝ] ℝ²,preserves S g ∧ (S.image g).card=S.card ∧
      NonCollinearFor 5 ((S.image g) : Set ℝ²) ∧
      (S.card+2*(linesWithPointsFor 4 ((S.image g) : Set ℝ²)).ncard)^2≤S.card^3 := by
  let d (i : I) : ℝ := ((Fintype.equivFin I i).val:ℝ)
  have inj : Function.Injective d := by
    intro i j h; apply (Fintype.equivFin I).injective; apply Fin.ext; exact_mod_cast (show ((Fintype.equivFin I i).val:ℝ)=(Fintype.equivFin I j).val from h)
  obtain ⟨t,_,reg⟩:=Erdos101DirectionalProjection.regular_exists d inj S
  let g:=Erdos101DirectionalProjection.proj d t
  have ok : preserves S g := ⟨reg.1,fun x hx y hy z hz ne =>
    ⟨reg.2.1 _ hx _ hy _ hz ne,maps_line g⟩⟩
  exact ⟨g,ok,card_image_of_injOn ok.1,four_line_bound S g four ok⟩

end Erdos101BoxPlane

/- Adding global arithmetic triples in prescribed directions. -/
noncomputable section
namespace Erdos101PrescribedCover
open Finset EuclideanGeometry Erdos101DirectionalProjection Erdos101DigitCopies Erdos101ProductBlocks
open scoped Classical

/-- Each fiber in each specified direction is a three-term progression.
The step depends only on the direction. -/
def covered (D : Finset ℝ) (Q : Finset ℝ²) :=
  ∃h : D→ℝ,(∀i,h i≠0) ∧ ∀i (z : ℝ²),z∈Q → ∃a : ℝ²,
    Erdos101ProductPlane.fiber Q i.val z=univ.image (fun c : Fin 3 => a+(c.val:ℝ) • !₂[h i,i.val*h i])

private theorem slopes (D : Finset ℝ) : ∃d : Vec (Index D),Function.Injective d ∧ ∀i : D,d (.inr i)=i.val := by
  obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset D
  obtain ⟨v,hv⟩:=Infinite.exists_notMem_finset (insert u D)
  have vu : v≠u := fun e => hv (e ▸ mem_insert_self ..)
  have vd : v∉D := fun h => hv (mem_insert_of_mem h)
  let d : Vec (Index D):=Sum.elim (fun i => if i=0 then u else v) Subtype.val
  refine ⟨d,?_,fun _ => rfl⟩
  rintro (a|a) (b|b) eq
  · fin_cases a <;> fin_cases b <;> simp_all [d]
  · exfalso; fin_cases a
    · exact hu (show u∈D from (show u=b.val from eq) ▸ b.property)
    · exact vd (show v∈D from (show v=b.val from eq) ▸ b.property)
  · exfalso; fin_cases b
    · exact hu ((show a.val=u from eq) ▸ a.property)
    · exact vd ((show a.val=v from eq) ▸ a.property)
  · exact congrArg Sum.inr (Subtype.ext eq)

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem step (d t : Vec (Index I)) (p : ℝ²) (s : Digits I) (i : I) (c : Fin 3) :
    proj d t (lift p (Function.update s i c))=proj d t (lift p (Function.update s i 0))+
      (c.val:ℝ) • !₂[t (.inr i),d (.inr i)*t (.inr i)] := by
  rw [←proj_axis,←map_smul,←map_add]
  congr 1; funext j; cases j with
  | inl j => simp [lift,unitAxis]
  | inr j => by_cases e : j=i <;> simp [lift,unitAxis,e]

omit [Fintype I] [DecidableEq I] in
private theorem off_axis {p q : ℝ²} {s v : Digits I} (i : I) :
    (∀j : Index I,j≠.inr i → lift p s j=lift q v j) ↔ p=q ∧ ∀j,j≠i → s j=v j := by
  constructor
  · intro h; constructor
    · ext j; exact h (.inl j) (by simp)
    · intro j ne; have e:=h (.inr j) (by simpa using ne)
      change ((s j).val:ℝ)=(v j).val at e; apply Fin.ext; exact_mod_cast e
  · rintro ⟨rfl,same⟩ (j|j) ne
    · rfl
    · change ((s j).val:ℝ)=(v j).val; rw [same j (by simpa using ne)]

private theorem full_cover (D : Finset ℝ) (S : Finset ℝ²) (d t : Vec (Index D))
    (given : ∀i : D,d (.inr i)=i.val) (nz : ∀i,t i≠0) (reg : regular d t (full S D)) :
    covered D ((full S D).image (proj d t)) := by
  let g:=proj d t
  let Q:=(full S D).image g
  refine ⟨fun i => t (.inr i),fun i => nz _,?_⟩
  intro i z hz; obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  obtain ⟨p,hp,s,rfl⟩:=mem_full.mp hx
  refine ⟨g (lift p (Function.update s i 0)),?_⟩; ext w; constructor
  · intro hw; obtain ⟨mem,level⟩:=mem_filter.mp hw
    obtain ⟨y,hy,rfl⟩:=mem_image.mp mem; obtain ⟨q,hq,v,rfl⟩:=mem_full.mp hy
    rw [←given] at level
    have off:=(reg.2.2 (.inr i) _ hy _ hx).mp level
    obtain ⟨qp,agree⟩:=(off_axis i).mp off
    subst q
    have eq : Function.update s i (v i)=v := by
      funext j; by_cases e : j=i <;> simp_all
    refine mem_image.mpr ⟨v i,mem_univ _,?_⟩
    have result:=step d t p s i (v i)
    rw [given,eq] at result
    exact result.symm
  · intro hw; obtain ⟨c,_,wc⟩:=mem_image.mp hw
    have result:=step d t p s i c
    rw [given] at result
    have eq : w=g (lift p (Function.update s i c)) := wc.symm.trans result.symm
    rw [eq]
    have hy : lift p (Function.update s i c)∈full S D := mem_full.mpr ⟨p,hp,_,rfl⟩
    refine mem_filter.mpr ⟨mem_image_of_mem _ hy,?_⟩
    rw [←given]
    apply (reg.2.2 (.inr i) _ hy _ hx).mpr
    exact (off_axis i).mpr ⟨rfl,fun j ne => Function.update_of_ne ne ..⟩

/-- Every no-five configuration can be replaced by an exact cover in
any fixed finite list of directions. Both its size and its four-line
count are multiplied by the same factor. -/
theorem prescribed_lift (D : Finset ℝ) (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃Q : Finset ℝ², Q.card=3^D.card*S.card ∧ NonCollinearFor 5 (Q : Set ℝ²) ∧
      (linesWithPointsFor 4 (Q : Set ℝ²)).ncard=3^D.card*(linesWithPointsFor 4 (S : Set ℝ²)).ncard ∧ covered D Q := by
  obtain ⟨d,distinct,given⟩:=slopes D
  obtain ⟨t,nz,reg⟩:=regular_exists d distinct (full S D)
  let g:=proj d t
  let Q:=(full S D).image g
  have ok : preserves (full S D) g := ⟨reg.1,fun x hx y hy z hz ne =>
    ⟨reg.2.1 _ hx _ hy _ hz ne, maps_line (proj d t)⟩⟩
  have cnt (k : ℕ) (hk : 4≤k) : (blocks k Q).card=3^D.card*(blocks k S).card := by
    have h:=map_count_inst (g:=g) (k:=k) ok (by omega)
    rw [h,full_blocks S hk,Fintype.card_coe]
  have c5 : NonCollinearFor 5 (Q : Set ℝ²) := (empty_five Q).mp (by rw [cnt 5 (by decide),(empty_five S).mpr cap,mul_zero])
  refine ⟨Q,?_,c5,?_,full_cover D S d t given nz reg⟩
  · change ((full S D).image g).card=_
    rw [card_image_of_injOn reg.1,full_card,Fintype.card_coe]
  · rw [←actual_four Q c5,←actual_four S cap,cnt 4 (by decide)]

end Erdos101PrescribedCover

/- Exact equivalence with the class covered by predetermined arithmetic triples. -/
noncomputable section
namespace Erdos101PrescribedCover
open EuclideanGeometry Erdos101ProductPlane Finset Filter Asymptotics
open scoped Classical Topology

def covered_gap (D : Finset ℝ) : Prop := ∀ε : ℝ,0<ε → ∃N : ℕ,∀Q : Finset ℝ²,N≤Q.card →
    NonCollinearFor 5 (Q : Set ℝ²) → covered D Q →
      ((linesWithPointsFor 4 (Q : Set ℝ²)).ncard : ℝ)<ε*(Q.card:ℝ)^2

/-- Fix any finite list of slopes in advance. The full conjecture is
equivalent to its restriction to sets covered by global arithmetic
triples in every one of those directions. -/
theorem gap_iff (D : Finset ℝ) : (type_of% @Erdos101.erdos_101) ↔ covered_gap D := by
  constructor
  · intro full ε ep
    obtain ⟨N,large⟩:=eventually_atTop.mp (full.bound (show 0<ε/2 by positivity))
    refine ⟨max 1 N,?_⟩; intro Q big cap _
    have pos : (0:ℝ)<Q.card := by exact_mod_cast (show 0<Q.card from (le_max_left ..).trans big)
    have upper:=large _ ((le_max_right ..).trans big)
    change ‖(Erdos101.numLinesWithFourPointMax Q.card:ℝ)‖≤ε/2*‖(Q.card:ℝ)^2‖ at upper
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at upper
    have cnt : (linesWithPointsFor 4 (Q : Set ℝ²)).ncard≤Erdos101.numLinesWithFourPointMax Q.card := by
      apply le_csSup
      · refine ⟨Q.card^2,?_⟩; rintro _ ⟨U,sz,finite,_,rfl⟩
        let S:=finite.toFinset; have e : (S : Set ℝ²)=U := finite.coe_toFinset
        have sc : S.card=Q.card := (Set.ncard_eq_toFinset_card U finite).symm.trans sz
        rw [←e,←four_card,←sc]; exact four_le_square S
      · exact ⟨(Q : Set ℝ²),Set.ncard_coe_finset _,Q.finite_toSet,cap,rfl⟩
    have rc : ((linesWithPointsFor 4 (Q : Set ℝ²)).ncard:ℝ)≤Erdos101.numLinesWithFourPointMax Q.card := by exact_mod_cast cnt
    nlinarith only [rc,upper,mul_pos ep (sq_pos_of_pos pos)]
  · intro test; apply IsLittleO.of_bound; intro ε ep
    let k : ℕ:=3^D.card
    have kp : 0<k := by dsimp [k]; positivity
    have kr : (0:ℝ)<k := by exact_mod_cast kp
    obtain ⟨N,small⟩:=test (ε/k) (div_pos ep kr)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n≤⌊ε*(n:ℝ)^2⌋₊ := by
      apply csSup_le'; rintro _ ⟨U,size,finite,capU,rfl⟩
      let S:=finite.toFinset
      have es : (S : Set ℝ²)=U := finite.coe_toFinset
      have sz : S.card=n := (Set.ncard_eq_toFinset_card U finite).symm.trans size
      have cap : NonCollinearFor 5 (S : Set ℝ²) := es ▸ capU
      have big : N≤S.card := sz ▸ hn
      rw [←es,←sz]; apply Nat.le_floor; apply le_of_lt
      obtain ⟨Q,sc,qcap,tc,cov⟩:=prescribed_lift D S cap
      change Q.card=k*S.card at sc
      change (linesWithPointsFor 4 (Q : Set ℝ²)).ncard=k*(linesWithPointsFor 4 (S : Set ℝ²)).ncard at tc
      have qbig : N≤Q.card := sc ▸ big.trans (Nat.le_mul_of_pos_left _ kp)
      have h:=small Q qbig qcap cov
      rw [sc,tc,Nat.cast_mul,Nat.cast_mul] at h
      apply lt_of_mul_lt_mul_left (a:=(k:ℝ)) _ kr.le
      calc _ < (ε/k)*((k:ℝ)*S.card)^2 := h
           _ = (k:ℝ)*(ε*(S.card:ℝ)^2) := by field_simp
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end Erdos101PrescribedCover
