import Mathlib
import FormalConjectures.ErdosProblems.«101»

-- Credit: @ubuwaits

/-!
# Four-point lines in finite products of bounded real alphabets

Fix K and take an arbitrary finite subset S of a product of real alphabets
of size at most K. Assume no five of its points are collinear. If n is its
size and t is the number of four-point lines, then

    t ≤ C(K)^(1/E) n^(2-1/E),      E = 3(12(K^4+2)(K^4+1)+1).

The spacing of the alphabets and the number of coordinates are arbitrary.
The absolute coefficient C(K) is defined in `Erdos101AlphabetPower.constant`.
`Erdos101AlphabetPower.planar_power_bound` proves the estimate in the official
Erdős 101 line-counting convention for every incidence-preserving plane image.

First maximize the number of four-point lines minus a linear cost, divided
by the square of the subset size. Any nonconstant partition of this core
whose parts cannot omit just one point of a line cuts at least δ³n²/8
lines. This partition result applies to unrestricted real configurations.

A nonconstant coordinate is one such partition. Three of its values specify
a division ratio for each line it cuts, so some ratio accounts for a fixed
fraction of all pairs. Quantitative graph Balog–Szemerédi–Gowers then finds
a large subset with small difference doubling.

Put L = K^4+1. For each coordinate choose an integer m between 1 and L for
which x + m y determines x and y on that alphabet. At most K^4 values of
m are forbidden there. Group the coordinates by m. Some group has at least
n^(1/L) distinct projections. Fix one representative y of each projection.
The sums x + m y are all distinct, forcing a lower bound on an (m+1)-fold
sumset. The Plünnecke–Ruzsa inequality converts this into the power bound.

The adjacent four-letter proof gives the sharper exponent 3/2 at K=4.
The graph lemmas below were formalized by Adam McKenna. Their source,
changes and Apache 2.0 license are retained in this file.
-/

noncomputable section
namespace Erdos101AlphabetPlane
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

end Erdos101AlphabetPlane

noncomputable section
namespace Erdos101AlphabetBlocks
open EuclideanGeometry Erdos101AlphabetPlane Finset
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

end Erdos101AlphabetBlocks

noncomputable section
namespace Erdos101AlphabetPoints
open Finset EuclideanGeometry
open scoped Classical
abbrev Space (J : Type*) := J→ℝ

/-- A coordinate that varies on a collinear set is injective there. -/
theorem coord_inj {J : Type*} {T : Finset (Space J)} (col : Collinear ℝ (T : Set (Space J))) {i : J}
    {a b : Space J} (ha : a∈T) (hb : b∈T) (diff : a i≠b i) : Set.InjOn (fun x : Space J => x i) (T : Set (Space J)) := by
  have ne : a≠b := fun h => diff (congrFun h i)
  intro p hp q hq eq
  obtain ⟨u,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (col.mem_affineSpan_of_mem_of_ne ha hb hp ne)
  obtain ⟨v,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (col.mem_affineSpan_of_mem_of_ne ha hb hq ne)
  simp [AffineMap.lineMap_apply_module] at eq
  have zero : (u-v)*(b i-a i)=0 := by linear_combination eq
  rw [sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr diff.symm))]

end Erdos101AlphabetPoints

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

/- The nine path-count and dependent-random-choice declarations below are
adapted from Adam McKenna's LeanFormalizations.Combinatorics.Additive.BalogSzemerediGowers,
commit db02244c25aecd74eb96d9186c922387824c1258. Unused declarations were
omitted and the surviving declarations moved from Finset to a separate namespace.
https://github.com/mysticflounder/lean-formalizations/blob/db02244c25aecd74eb96d9186c922387824c1258/lean/LeanFormalizations/Combinatorics/Additive/BalogSzemerediGowers.lean
-/
namespace Erdos101AlphabetPath
open Finset
open scoped Pointwise

/--
**Length-3 path count is dominated by a triple-rep count in `S × S × S`.**

For a bipartite graph `E ⊆ A ×ˢ B` over an additive commutative group, fix a
restricted sumset `S` containing all sums `p.1 + p.2` for `p ∈ E`. For any
`a, b ∈ G`, the number of length-3 paths `a — b₁ — a₁ — b` in `E` is at most
the number of triples `(s₁, s₂, s₃) ∈ S × S × S` with `s₁ - s₂ + s₃ = a + b`.

Proof: the map `(b₁, a₁) ↦ (a + b₁, a₁ + b₁, a₁ + b)` sends each path to a
triple in `S × S × S` (because each edge `(x, y) ∈ E` has `x + y ∈ S`) summing
to `a + b` under `s₁ - s₂ + s₃`. It is injective: `b₁` is recovered from
`(a + b₁) - a` (or equivalently from the first coordinate minus the constant `a`),
and `a₁` is recovered from the third coordinate as `(a₁ + b) - b`.

Used by `graph_balogSzemerediGowers_restricted_sumset` to bridge the pointwise
length-3 path count (supplied by `dense_bipartite_has_path3_rectangle` via
dependent random choice) to the triple-rep multiplicity hypothesis of
`restricted_sumset_via_multiplicity`. Tao-Vu, *Additive Combinatorics*, §6.4
(Cor. 6.20).
-/
lemma path3_count_le_triple_rep_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B S : Finset G) (E : Finset (G × G)) (hSdef : ∀ p ∈ E, p.1 + p.2 ∈ S)
    (a b : G) :
    (((B ×ˢ A).filter fun q : G × G ↦
        (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℕ)
    ≤ ((S ×ˢ S ×ˢ S).filter
        fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card := by
  -- Define the map (b₁, a₁) ↦ (a + b₁, a₁ + b₁, a₁ + b).
  set f : G × G → G × G × G := fun q ↦ (a + q.1, q.2 + q.1, q.2 + b) with hf_def
  set src : Finset (G × G) :=
    (B ×ˢ A).filter (fun q : G × G ↦
      (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E) with hsrc_def
  set tgt : Finset (G × G × G) :=
    (S ×ˢ S ×ˢ S).filter (fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b)
    with htgt_def
  apply Finset.card_le_card_of_injOn f
  · -- MapsTo: f sends src into tgt.
    intro q hq
    simp only [hsrc_def, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_product] at hq
    obtain ⟨⟨_hq1B, _hq2A⟩, hEab1, hEa1b1, hEa1b⟩ := hq
    have hs1 : a + q.1 ∈ S := hSdef (a, q.1) hEab1
    have hs2 : q.2 + q.1 ∈ S := hSdef (q.2, q.1) hEa1b1
    have hs3 : q.2 + b ∈ S := hSdef (q.2, b) hEa1b
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨hs1, Finset.mem_product.mpr ⟨hs2, hs3⟩⟩
    · -- (a + b₁) - (a₁ + b₁) + (a₁ + b) = a + b.
      show (a + q.1) - (q.2 + q.1) + (q.2 + b) = a + b
      abel
  · -- InjOn: f is injective on src.
    intro q₁ _hq₁ q₂ _hq₂ hfeq
    -- f q₁ = f q₂ means (a + q₁.1, q₁.2 + q₁.1, q₁.2 + b) = (a + q₂.1, …, q₂.2 + b).
    -- Project out the first and third coordinates of the triple equality.
    have h1 : a + q₁.1 = a + q₂.1 := by
      have := congrArg Prod.fst hfeq
      simpa [hf_def] using this
    have h3 : q₁.2 + b = q₂.2 + b := by
      have := congrArg (fun p : G × G × G ↦ p.2.2) hfeq
      simpa [hf_def] using this
    have hq1eq : q₁.1 = q₂.1 := add_left_cancel h1
    have hq2eq : q₁.2 = q₂.2 := add_right_cancel h3
    exact Prod.ext hq1eq hq2eq

/--
**DRC step (Fox-Sudakov Lemma 5.1, "pair DRC").** For a bipartite graph
`F ⊆ X × Y` of density `c := |F| / (|X| · |Y|)` and any `0 < ε ≤ 1`, there
exists `U ⊆ X` such that
* `(c / 2) |X| ≤ |U|`, AND
* the number of ordered pairs `(x, x') ∈ U × U` with codegree
  `|N(x) ∩ N(x')| < (ε c² / 2) |Y|` is at most `ε |U|²`.

Proof (random choice): pick `v ∈ Y` uniformly and set `U := N(v) ⊆ X`. The
indicator `|U|² = (Σ_x [v ∈ N(x)])²` has expectation `≥ (E|U|)² = c² |X|²` by
Cauchy-Schwarz. For "bad" ordered pairs `(x, x')` with codegree
`< (ε c² / 2) |Y|`, the probability `P(v ∈ N(x) ∩ N(x'))` is `< ε c² / 2`, so
the expected number `Z` of bad pairs inside `U² ` is `< (ε c² / 2) |X|²`.
Hence `E[|U|² − Z/ε] ≥ (c² / 2) |X|²`, and there is a choice of `v` realizing
`|U|² ≥ (c² / 2) |X|²` (so `|U| ≥ (c / √2) |X| ≥ (c/2)|X|`) and
`Z ≤ ε |U|²`. Reference: Fox-Sudakov 2011, Lemma 5.1.
-/
lemma graph_pair_dependentRandomChoice {G : Type*} [DecidableEq G]
    (X Y : Finset G) (hX : X.Nonempty) (hY : Y.Nonempty)
    (F : Finset (G × G)) (hF_sub : F ⊆ X ×ˢ Y)
    (c : ℝ) (hc_pos : 0 < c) (_hc_le : c ≤ 1)
    (hF_dense : c * (X.card : ℝ) * (Y.card : ℝ) ≤ (F.card : ℝ))
    (ε : ℝ) (hε_pos : 0 < ε) (_hε_le : ε ≤ 1) :
    ∃ U : Finset G, U ⊆ X ∧
      (c / 2) * (X.card : ℝ) ≤ (U.card : ℝ) ∧
      (((U ×ˢ U).filter fun p : G × G ↦
        (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
          (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) <
        (ε * c ^ 2 / 2) * (Y.card : ℝ)).card : ℝ) ≤
      ε * (U.card : ℝ) ^ 2 := by
  have hX_real_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hY_real_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hX_nn : (0 : ℝ) ≤ (X.card : ℝ) := le_of_lt hX_real_pos
  have hY_nn : (0 : ℝ) ≤ (Y.card : ℝ) := le_of_lt hY_real_pos
  -- `U(v) := { x ∈ X : (x, v) ∈ F }`.
  set U : G → Finset G := fun v ↦ X.filter (fun x ↦ (x, v) ∈ F) with hU_def
  -- "Bad" ordered pairs in `X × X` (independent of `v`).
  set Bad : Finset (G × G) := (X ×ˢ X).filter fun p : G × G ↦
    (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
      (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) <
    (ε * c ^ 2 / 2) * (Y.card : ℝ) with hBad_def
  -- The bad-in-U(v) finset is the restriction of `Bad` to `U(v) × U(v)`.
  set BadInV : G → Finset (G × G) := fun v ↦
    (U v ×ˢ U v).filter fun p : G × G ↦
      (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
        (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) <
      (ε * c ^ 2 / 2) * (Y.card : ℝ) with hBadInV_def
  -- Step 1: Σ_v |U(v)| = |F|.
  have hSum_U_card : ∑ v ∈ Y, ((U v).card : ℝ) = (F.card : ℝ) := by
    have hF_filter : F = (X ×ˢ Y).filter (fun p : G × G ↦ p ∈ F) := by
      ext p
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · exact Finset.mem_filter.mpr ⟨hF_sub hp, hp⟩
      · exact (Finset.mem_filter.mp hp).2
    have hF_card_eq : (F.card : ℝ) = ∑ v ∈ Y, ((U v).card : ℝ) := by
      conv_lhs => rw [hF_filter]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      push_cast
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [U, Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      rfl
    linarith
  -- Step 2: Σ_v |U(v)|² = Σ_{(x,x') ∈ X × X} codeg(x, x').
  set codeg : G × G → ℝ := fun p : G × G ↦
    (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
      (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) with hcodeg_def
  have hcodeg_nn : ∀ p, 0 ≤ codeg p := fun p ↦ Nat.cast_nonneg _
  have hSum_U_sq : ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 = ∑ p ∈ X ×ˢ X, codeg p := by
    have hStep : ∀ v ∈ Y,
        ((U v).card : ℝ) ^ 2 = ((U v ×ˢ U v).card : ℝ) := by
      intro v _
      rw [Finset.card_product]
      push_cast; ring
    rw [Finset.sum_congr rfl hStep]
    -- Σ_v |U(v) × U(v)| = Σ_v #{(x, x') ∈ X × X : (x, v) ∈ F ∧ (x', v) ∈ F}.
    have hStep2 : ∀ v ∈ Y, ((U v ×ˢ U v).card : ℝ) =
        (((X ×ˢ X).filter (fun p : G × G ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F)).card : ℝ) := by
      intro v _
      have hSet : U v ×ˢ U v =
          (X ×ˢ X).filter (fun p : G × G ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F) := by
        ext p
        simp only [Finset.mem_product, Finset.mem_filter, U]
        tauto
      rw [hSet]
    rw [Finset.sum_congr rfl hStep2]
    -- Swap sums: Σ_v #{(x,x'): (x,v)∈F ∧ (x',v)∈F} = Σ_{(x,x')} codeg(x,x').
    rw [show (∑ v ∈ Y,
        (((X ×ˢ X).filter (fun p : G × G ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F)).card : ℝ)) =
        ∑ v ∈ Y, ∑ p ∈ X ×ˢ X,
          (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) from by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast; rfl]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    -- codeg(p) = #{v ∈ Y : (p.1, v) ∈ F ∧ (p.2, v) ∈ F}.
    have hcodeg_eq : codeg p =
        ∑ v ∈ Y, (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) := by
      simp only [codeg]
      rw [show (Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩ (Y.filter (fun y ↦ (p.2, y) ∈ F))
          = Y.filter (fun y ↦ (p.1, y) ∈ F ∧ (p.2, y) ∈ F) from by
        ext y; simp only [Finset.mem_inter, Finset.mem_filter]; tauto]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast; rfl
    rw [hcodeg_eq]
  -- Step 3: Cauchy-Schwarz: |F|² ≤ |Y| · Σ_v |U(v)|².
  have hCS : (F.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ : G ↦ (1 : ℝ))
      (fun v ↦ ((U v).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [hSum_U_card] at h
    exact h
  -- Step 4: c²|X|²|Y| ≤ Σ_v |U(v)|².
  have hSum_U_sq_lb : c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤
      ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 := by
    have hc_nn : 0 ≤ c := le_of_lt hc_pos
    have hF_dense_nn : 0 ≤ c * (X.card : ℝ) * (Y.card : ℝ) :=
      mul_nonneg (mul_nonneg hc_nn hX_nn) hY_nn
    have hF_sq : (c * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 ≤ (F.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ hF_dense_nn hF_dense 2
    have hY_pos : 0 < (Y.card : ℝ) := hY_real_pos
    have h := le_trans hF_sq hCS
    have hrw : (c * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 =
        (Y.card : ℝ) * (c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) := by ring
    rw [hrw] at h
    exact le_of_mul_le_mul_left h hY_pos
  -- Step 5: Σ_v |BadInV(v)| ≤ (ε c² / 2) |X|² |Y|.
  -- For each bad pair (x, x'), the number of v ∈ Y with x, x' ∈ U(v) equals
  -- codeg(x, x') ≤ (ε c² / 2)|Y|.
  have hSum_BadInV_le : ∑ v ∈ Y, ((BadInV v).card : ℝ) ≤
      (ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by
    -- Σ_v |BadInV(v)| = Σ_{p ∈ Bad} codeg(p).
    have hSwap : ∑ v ∈ Y, ((BadInV v).card : ℝ) = ∑ p ∈ Bad, codeg p := by
      -- Σ_v #{(x,x') ∈ U(v)² : p ∈ Bad}.
      have hStep : ∀ v ∈ Y, ((BadInV v).card : ℝ) =
          ∑ p ∈ Bad, (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) := by
        intro v _
        -- BadInV(v) = Bad.filter (p ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F).
        have hBadInV_eq : BadInV v =
            Bad.filter (fun p ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F) := by
          ext p
          simp only [BadInV, Bad, Finset.mem_filter, Finset.mem_product, U,
            Finset.mem_filter]
          tauto
        rw [hBadInV_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast; rfl
      rw [Finset.sum_congr rfl hStep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hcodeg_eq : codeg p =
          ∑ v ∈ Y, (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) := by
        simp only [codeg]
        rw [show (Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩ (Y.filter (fun y ↦ (p.2, y) ∈ F))
            = Y.filter (fun y ↦ (p.1, y) ∈ F ∧ (p.2, y) ∈ F) from by
          ext y; simp only [Finset.mem_inter, Finset.mem_filter]; tauto]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast; rfl
      rw [hcodeg_eq]
    rw [hSwap]
    -- Σ_{p ∈ Bad} codeg(p) ≤ |Bad| · (εc²/2)|Y| ≤ |X|² · (εc²/2)|Y|.
    have hBad_sub : Bad ⊆ X ×ˢ X := Finset.filter_subset _ _
    have hBad_card_le : (Bad.card : ℝ) ≤ ((X ×ˢ X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hBad_sub
    have hXX_card : ((X ×ˢ X).card : ℝ) = (X.card : ℝ) ^ 2 := by
      rw [Finset.card_product]; push_cast; ring
    have hBad_card_le_X_sq : (Bad.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
      rw [← hXX_card]; exact hBad_card_le
    have hτ_nn : 0 ≤ (ε * c ^ 2 / 2) * (Y.card : ℝ) := by positivity
    have hPointwise : ∀ p ∈ Bad, codeg p ≤ (ε * c ^ 2 / 2) * (Y.card : ℝ) := by
      intro p hp
      simp only [Bad, Finset.mem_filter] at hp
      exact le_of_lt hp.2
    calc ∑ p ∈ Bad, codeg p
        ≤ ∑ _p ∈ Bad, (ε * c ^ 2 / 2) * (Y.card : ℝ) :=
          Finset.sum_le_sum hPointwise
      _ = (Bad.card : ℝ) * ((ε * c ^ 2 / 2) * (Y.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ) ^ 2 * ((ε * c ^ 2 / 2) * (Y.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hBad_card_le_X_sq hτ_nn
      _ = (ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by ring
  -- Step 6: Σ_v Φ(v) ≥ (c² / 2) |X|² |Y|, where Φ(v) = |U(v)|² − (1/ε) |BadInV(v)|.
  set Φ : G → ℝ := fun v ↦
    ((U v).card : ℝ) ^ 2 - (1 / ε) * ((BadInV v).card : ℝ) with hΦ_def
  have hε_inv_pos : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε_pos
  have hε_inv_nn : (0 : ℝ) ≤ 1 / ε := le_of_lt hε_inv_pos
  have hSum_Φ_lb : (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ ∑ v ∈ Y, Φ v := by
    have hSplit : ∑ v ∈ Y, Φ v =
        (∑ v ∈ Y, ((U v).card : ℝ) ^ 2) - (1 / ε) * ∑ v ∈ Y, ((BadInV v).card : ℝ) := by
      simp only [Φ]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hSplit]
    have h1 : c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 :=
      hSum_U_sq_lb
    have h2 : (1 / ε) * ∑ v ∈ Y, ((BadInV v).card : ℝ) ≤
        (1 / ε) * ((ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hSum_BadInV_le hε_inv_nn
    have h2' : (1 / ε) * ((ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) =
        (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by
      field_simp
    rw [h2'] at h2
    linarith
  -- Step 7: Extract a `v` with Φ(v) ≥ (c²/2)|X|².
  have hSum_Φ_const : (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) =
      ∑ _v ∈ Y, (c ^ 2 / 2) * (X.card : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hSum_Φ_const] at hSum_Φ_lb
  obtain ⟨v, _hvY, hΦv⟩ := Finset.exists_le_of_sum_le hY hSum_Φ_lb
  -- Step 8: For this `v`, derive |U(v)| ≥ (c/2)|X| and |BadInV(v)| ≤ ε|U(v)|².
  -- From hΦv : (c²/2)|X|² ≤ |U(v)|² - (1/ε)|BadInV(v)|.
  -- Since |BadInV(v)| ≥ 0, |U(v)|² ≥ (c²/2)|X|² ≥ (c/2)²|X|² (because c ≤ 1).
  have hU_card_nn : (0 : ℝ) ≤ ((U v).card : ℝ) := Nat.cast_nonneg _
  have hBadInV_nn : (0 : ℝ) ≤ ((BadInV v).card : ℝ) := Nat.cast_nonneg _
  have hU_sq_lb : (c ^ 2 / 2) * (X.card : ℝ) ^ 2 ≤ ((U v).card : ℝ) ^ 2 := by
    have h1 : (1 / ε) * ((BadInV v).card : ℝ) ≥ 0 :=
      mul_nonneg hε_inv_nn hBadInV_nn
    linarith
  have hc_sq_half_ge_c_half_sq : (c / 2) ^ 2 ≤ c ^ 2 / 2 := by
    have hc_nn : 0 ≤ c := le_of_lt hc_pos
    have : (c / 2) ^ 2 = c ^ 2 / 4 := by ring
    rw [this]
    -- c²/4 ≤ c²/2 ↔ c² ≥ 0.
    nlinarith [sq_nonneg c]
  have hU_card_lb : (c / 2) * (X.card : ℝ) ≤ ((U v).card : ℝ) := by
    have hc_half_X_nn : (0 : ℝ) ≤ (c / 2) * (X.card : ℝ) :=
      mul_nonneg (by linarith) hX_nn
    have hsq_chain : ((c / 2) * (X.card : ℝ)) ^ 2 ≤ ((U v).card : ℝ) ^ 2 := by
      calc ((c / 2) * (X.card : ℝ)) ^ 2
          = (c / 2) ^ 2 * (X.card : ℝ) ^ 2 := by ring
        _ ≤ (c ^ 2 / 2) * (X.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hc_sq_half_ge_c_half_sq (sq_nonneg _)
        _ ≤ ((U v).card : ℝ) ^ 2 := hU_sq_lb
    have hsqrt := Real.sqrt_le_sqrt hsq_chain
    rwa [Real.sqrt_sq hc_half_X_nn, Real.sqrt_sq hU_card_nn] at hsqrt
  -- |BadInV(v)| ≤ ε |U(v)|².
  have hBadInV_le : ((BadInV v).card : ℝ) ≤ ε * ((U v).card : ℝ) ^ 2 := by
    -- From hΦv: (c²/2)|X|² ≤ |U(v)|² − (1/ε)|BadInV(v)|.
    -- So (1/ε)|BadInV(v)| ≤ |U(v)|² − (c²/2)|X|² ≤ |U(v)|².
    have h1 : (1 / ε) * ((BadInV v).card : ℝ) ≤ ((U v).card : ℝ) ^ 2 := by
      have hX_sq_nn : 0 ≤ (c ^ 2 / 2) * (X.card : ℝ) ^ 2 := by positivity
      linarith
    have h2 : ((BadInV v).card : ℝ) ≤ ε * ((U v).card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
      have heq : ε * ((1 / ε) * ((BadInV v).card : ℝ)) = ((BadInV v).card : ℝ) := by
        field_simp
      rw [heq] at this
      exact this
    exact h2
  -- Step 9: Package the witness.
  refine ⟨U v, ?_, hU_card_lb, ?_⟩
  · simp only [U]; exact Finset.filter_subset _ _
  · exact hBadInV_le

/--
**High-degree subset density.** For `E ⊆ A ×ˢ B` with `|A| = |B| = n` and
`δ n² ≤ |E|`, the subset `A₁ := { a ∈ A : (δ/2) n ≤ |Nb(a)| }` has
`(δ/2) n ≤ |A₁|` and `e(A₁, B) ≥ (δ/2) n²` (where `e(A₁, B) := |E ∩ (A₁ ×ˢ B)|`).

Standard rare/popular split: rows with `|Nb(a)| < (δ/2) n` contribute
`< (δ/2) n²` edges, so the popular rows in `A₁` contribute `≥ (δ/2) n²`.
Combined with the pointwise bound `|Nb(a)| ≤ n` on `A₁`, this gives
`|A₁| · n ≥ (δ/2) n²`, i.e. `|A₁| ≥ (δ/2) n`.
-/
lemma graph_high_degree_subset_lb {G : Type*} [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    (δ / 2) * (A.card : ℝ) ≤
      ((A.filter (fun a ↦
        (δ / 2) * (B.card : ℝ) ≤
          ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ))).card : ℝ) ∧
    (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤
      ((E.filter (fun p : G × G ↦
        (δ / 2) * (B.card : ℝ) ≤
          ((B.filter (fun b ↦ (p.1, b) ∈ E)).card : ℝ))).card : ℝ) := by
  classical
  set rowDeg : G → ℕ := fun a ↦ (B.filter (fun b ↦ (a, b) ∈ E)).card with hrowDeg_def
  set Apop : Finset G := A.filter (fun a ↦ (δ / 2) * (B.card : ℝ) ≤ (rowDeg a : ℝ))
    with hApop_def
  set Epop : Finset (G × G) := E.filter (fun p : G × G ↦
    (δ / 2) * (B.card : ℝ) ≤ ((B.filter (fun b ↦ (p.1, b) ∈ E)).card : ℝ))
    with hEpop_def
  have hApop_sub : Apop ⊆ A := Finset.filter_subset _ _
  have hEpop_sub : Epop ⊆ E := Finset.filter_subset _ _
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := le_of_lt hA_pos
  have hBcard_eq : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAB.symm
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by rw [hBcard_eq]; exact hA_pos
  have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := le_of_lt hB_pos
  have hrowDeg_le : ∀ a, rowDeg a ≤ B.card := fun a ↦
    Finset.card_le_card (Finset.filter_subset _ _)
  have hrowDeg_le_R : ∀ a, (rowDeg a : ℝ) ≤ (B.card : ℝ) := fun a ↦ by
    exact_mod_cast hrowDeg_le a
  have hSumRow : ∑ a ∈ A, (rowDeg a : ℕ) = E.card := by
    have step1 : ∀ a, rowDeg a = ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) := fun a ↦ by
      simp only [rowDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    have step2 : ∑ a ∈ A, rowDeg a = ∑ p ∈ A ×ˢ B, (if p ∈ E then 1 else 0) := by
      simp_rw [step1, Finset.sum_product]
    have step3 :
        ∑ p ∈ A ×ˢ B, (if p ∈ E then 1 else 0) = ((A ×ˢ B).filter (· ∈ E)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have step4 : (A ×ˢ B).filter (· ∈ E) = E := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE_sub h, h⟩⟩
    rw [step2, step3, step4]
  have hSumRow_real : ∑ a ∈ A, (rowDeg a : ℝ) = (E.card : ℝ) := by
    have h := hSumRow
    have hcast : ((∑ a ∈ A, rowDeg a : ℕ) : ℝ) = (E.card : ℝ) := by exact_mod_cast h
    push_cast at hcast; exact hcast
  have hsplit_A : ∑ a ∈ A, (rowDeg a : ℝ) =
      (∑ a ∈ Apop, (rowDeg a : ℝ)) + ∑ a ∈ A \ Apop, (rowDeg a : ℝ) := by
    rw [← Finset.sum_sdiff hApop_sub]; ring
  have hrare : ∑ a ∈ A \ Apop, (rowDeg a : ℝ) ≤
      ((A \ Apop).card : ℝ) * ((δ / 2) * (B.card : ℝ)) := by
    rw [show ((A \ Apop).card : ℝ) * ((δ / 2) * (B.card : ℝ)) =
              ∑ _a ∈ A \ Apop, ((δ / 2) * (B.card : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_sdiff, hApop_def, Finset.mem_filter] at ha
    have hnot := ha.2
    by_contra hgt
    push Not at hgt
    exact hnot ⟨ha.1, le_of_lt hgt⟩
  have hAdiff_le_A : ((A \ Apop).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := A) (t := Apop))
  have hδ2B_nn : 0 ≤ (δ / 2) * (B.card : ℝ) := by positivity
  have hrare' : ∑ a ∈ A \ Apop, (rowDeg a : ℝ) ≤ (A.card : ℝ) * ((δ / 2) * (B.card : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hAdiff_le_A hδ2B_nn
    linarith [hrare]
  have hSumApop : ∑ a ∈ Apop, (rowDeg a : ℕ) = Epop.card := by
    have step1 : ∀ a, rowDeg a = ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) := fun a ↦ by
      simp only [rowDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    have step2 : ∑ a ∈ Apop, rowDeg a = ∑ p ∈ Apop ×ˢ B, (if p ∈ E then 1 else 0) := by
      simp_rw [step1, Finset.sum_product]
    have step3 : ∑ p ∈ Apop ×ˢ B, (if p ∈ E then 1 else 0) =
        ((Apop ×ˢ B).filter (· ∈ E)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have step4 : (Apop ×ˢ B).filter (· ∈ E) = Epop := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, hEpop_def, hApop_def, hrowDeg_def]
      constructor
      · rintro ⟨⟨⟨hp1A, hp1pop⟩, _hp2⟩, hpE⟩
        exact ⟨hpE, hp1pop⟩
      · rintro ⟨hpE, hpop⟩
        have hpAB := hE_sub hpE
        rw [Finset.mem_product] at hpAB
        exact ⟨⟨⟨hpAB.1, hpop⟩, hpAB.2⟩, hpE⟩
    rw [step2, step3, step4]
  have hSumApop_real : ∑ a ∈ Apop, (rowDeg a : ℝ) = (Epop.card : ℝ) := by
    have h := hSumApop
    have hcast : ((∑ a ∈ Apop, rowDeg a : ℕ) : ℝ) = (Epop.card : ℝ) := by exact_mod_cast h
    push_cast at hcast; exact hcast
  have hE_dense' : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ a ∈ A, (rowDeg a : ℝ) := by
    rw [hSumRow_real]; exact hE_dense
  have hEpop_lb : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Epop.card : ℝ) := by
    have : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ a ∈ Apop, (rowDeg a : ℝ) := by
      have hδ_split : δ * (A.card : ℝ) * (B.card : ℝ) =
          (δ / 2) * (A.card : ℝ) * (B.card : ℝ) + (A.card : ℝ) * ((δ / 2) * (B.card : ℝ)) := by
        ring
      linarith [hE_dense', hsplit_A, hrare', hδ_split]
    linarith [this, hSumApop_real]
  have hApop_sum_ub : ∑ a ∈ Apop, (rowDeg a : ℝ) ≤ (Apop.card : ℝ) * (B.card : ℝ) := by
    rw [show (Apop.card : ℝ) * (B.card : ℝ) = ∑ _a ∈ Apop, (B.card : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a _ ↦ hrowDeg_le_R a
  have hApop_lb : (δ / 2) * (A.card : ℝ) ≤ (Apop.card : ℝ) := by
    have h1 : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Apop.card : ℝ) * (B.card : ℝ) := by
      calc (δ / 2) * (A.card : ℝ) * (B.card : ℝ)
          ≤ (Epop.card : ℝ) := hEpop_lb
        _ = ∑ a ∈ Apop, (rowDeg a : ℝ) := hSumApop_real.symm
        _ ≤ (Apop.card : ℝ) * (B.card : ℝ) := hApop_sum_ub
    exact le_of_mul_le_mul_right h1 hB_pos
  exact ⟨hApop_lb, hEpop_lb⟩

/--
**Markov refinement helper.** Given `U` and a bad-pair count bound
`#{(a, a') ∈ U×U : codeg_E(a, a') < τ} ≤ κ · |U|²`, produce
`A' ⊆ U` with `|A'| ≥ |U|/2` (when `κ ≤ 1/4`) such that for every
`a ∈ A'` the bad-partner count `#{a' ∈ U : codeg_E(a, a') < τ}` is
`≤ 2κ · |U|`.  Used inside `graph_dependentRandomChoice_payoff_pointwise_witness` with
`κ := δ/16`, giving `2κ = δ/8`.
-/
private lemma graph_dependentRandomChoice_markov_refinement {G : Type*} [DecidableEq G]
    (B U : Finset G) (E : Finset (G × G)) (τ : ℝ) (κ : ℝ)
    (hκ_pos : 0 < κ) (hUpos : (0 : ℝ) < (U.card : ℝ))
    (hbadCount : (((U ×ˢ U).filter fun p : G × G ↦
        ((B.filter fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
      ≤ κ * (U.card : ℝ) ^ 2) :
    ∃ A' : Finset G, A' ⊆ U ∧
      (1 - 1 / 2) * (U.card : ℝ) ≤ (A'.card : ℝ) ∧
      (∀ a ∈ A',
        ((U.filter fun a₁ ↦
          ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
          ≤ 2 * κ * (U.card : ℝ)) := by
  classical
  -- Bad partners of `a` in U.
  set badPartner : G → Finset G := fun a ↦
    U.filter (fun a₁ ↦
      ((B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card : ℝ) < τ)
    with hbadPartner_def
  set A' : Finset G := U.filter (fun a ↦
    ((badPartner a).card : ℝ) ≤ 2 * κ * (U.card : ℝ)) with hA'_def
  have hA'_sub : A' ⊆ U := Finset.filter_subset _ _
  -- Sum of bad-partner cards equals bad-pair count (fiber over first coord).
  set badPairs : Finset (G × G) := (U ×ˢ U).filter (fun p : G × G ↦
    ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ)
    with hbadPairs_def
  have hbadSum : (badPairs.card : ℝ) = ∑ a ∈ U, ((badPartner a).card : ℝ) := by
    have hN : badPairs.card = ∑ a ∈ U, (badPartner a).card := by
      rw [hbadPairs_def, hbadPartner_def]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hcast : ((∑ a ∈ U, (badPartner a).card : ℕ) : ℝ) = (badPairs.card : ℝ) := by
      exact_mod_cast hN.symm
    push_cast at hcast; linarith
  -- Markov lower bound on Σ over U \ A'.
  have hsum_split :
      ∑ a ∈ U, ((badPartner a).card : ℝ) =
        (∑ a ∈ A', ((badPartner a).card : ℝ)) +
        ∑ a ∈ U \ A', ((badPartner a).card : ℝ) := by
    rw [← Finset.sum_sdiff hA'_sub]; ring
  have hsum_diff_ge :
      ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ)) ≤
        ∑ a ∈ U \ A', ((badPartner a).card : ℝ) := by
    rw [show ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ)) =
            ∑ _a ∈ U \ A', (2 * κ * (U.card : ℝ)) from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_sdiff, hA'_def, Finset.mem_filter] at ha
    have hnot := ha.2
    by_contra hge
    push Not at hge
    exact hnot ⟨ha.1, le_of_lt hge⟩
  have hpartner_nn : ∀ a, 0 ≤ ((badPartner a).card : ℝ) := fun a ↦ Nat.cast_nonneg _
  have hsum_A'_nn : 0 ≤ ∑ a ∈ A', ((badPartner a).card : ℝ) :=
    Finset.sum_nonneg fun a _ ↦ hpartner_nn a
  -- Combine: |U\A'| · 2κ|U| ≤ Σ over U ≤ |badPairs| ≤ κ|U|².  Hence |U\A'| ≤ |U|/2.
  have hdiff_card_le : ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ)) ≤
      κ * (U.card : ℝ) ^ 2 := by
    calc ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ))
        ≤ ∑ a ∈ U \ A', ((badPartner a).card : ℝ) := hsum_diff_ge
      _ ≤ ∑ a ∈ U, ((badPartner a).card : ℝ) := by linarith
      _ = (badPairs.card : ℝ) := hbadSum.symm
      _ ≤ κ * (U.card : ℝ) ^ 2 := hbadCount
  have hcoeff_pos : 0 < 2 * κ * (U.card : ℝ) := by positivity
  have hdiff_le_half : ((U \ A').card : ℝ) ≤ (U.card : ℝ) / 2 := by
    have heq : κ * (U.card : ℝ) ^ 2 = ((U.card : ℝ) / 2) * (2 * κ * (U.card : ℝ)) := by ring
    rw [heq] at hdiff_card_le
    exact le_of_mul_le_mul_right hdiff_card_le hcoeff_pos
  have hA'_card_real : ((U \ A').card : ℝ) + (A'.card : ℝ) = (U.card : ℝ) := by
    have h : (U \ A').card + A'.card = U.card := Finset.card_sdiff_add_card_eq_card hA'_sub
    exact_mod_cast h
  have hA'_lb : (U.card : ℝ) / 2 ≤ (A'.card : ℝ) := by linarith
  refine ⟨A', hA'_sub, ?_, ?_⟩
  · linarith
  · intro a ha
    rw [hA'_def, Finset.mem_filter] at ha
    exact ha.2

/--
**Popular columns helper.** For `U ⊆ A` with row degree `≥ ρ · |B|` for every
`a ∈ U` (in the sense of `|{b ∈ B : (a, b) ∈ E}| ≥ ρ · |B|`), the rare/popular
split on columns produces `B' ⊆ B` of cardinality `≥ (ρ/2) · |B|` such that
every `b ∈ B'` has `|{a ∈ U : (a, b) ∈ E}| ≥ (ρ/2) · |U|`.
-/
private lemma graph_dependentRandomChoice_popular_columns {G : Type*} [DecidableEq G]
    (A B : Finset G) (hAB : A.card = B.card)
    (E : Finset (G × G)) (_hE_sub : E ⊆ A ×ˢ B)
    (U : Finset G) (hU_sub : U ⊆ A)
    (hU_pos : (0 : ℝ) < (U.card : ℝ))
    (ρ : ℝ) (hρ_pos : 0 < ρ) (_hρ_le_one : ρ ≤ 1)
    (hrowDeg_lb : ∀ a ∈ U, ρ * (B.card : ℝ) ≤
      ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ)) :
    ∃ B' : Finset G, B' ⊆ B ∧
      (ρ / 2) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      (∀ b ∈ B', (ρ / 2) * (U.card : ℝ) ≤
        ((U.filter fun a ↦ (a, b) ∈ E).card : ℝ)) := by
  classical
  -- |B| > 0 since |B| = |A| and U ⊆ A nonempty.
  have hBcard_nat : B.card = A.card := hAB.symm
  have hUcard_le_A : (U.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hU_sub
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hU_pos hUcard_le_A
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    have : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hBcard_nat
    rw [this]; exact hA_pos
  -- Column count.
  set colCount : G → ℕ := fun b ↦ (U.filter (fun a ↦ (a, b) ∈ E)).card with hcolCount_def
  set B' : Finset G := B.filter (fun b ↦ (ρ / 2) * (U.card : ℝ) ≤ (colCount b : ℝ)) with hB'_def
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  -- Edge count from U: Σ_a∈U rowDeg(a) ≥ ρ|U||B|.  Also = Σ_b colCount b.
  set rowDeg : G → ℕ := fun a ↦ (B.filter (fun b ↦ (a, b) ∈ E)).card with hrowDeg_def
  -- Σ over U of rowDeg = Σ over B of colCount: both count {(a, b) ∈ U × B : (a, b) ∈ E}.
  have hSwap : ∑ a ∈ U, (rowDeg a : ℕ) = ∑ b ∈ B, (colCount b : ℕ) := by
    have hrowDeg_eq : ∀ a, rowDeg a = ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) := fun a ↦ by
      simp only [rowDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hcolCount_eq : ∀ b, colCount b = ∑ a ∈ U, (if (a, b) ∈ E then 1 else 0) := fun b ↦ by
      simp only [colCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [hrowDeg_eq, hcolCount_eq]
    rw [Finset.sum_comm]
  have hSwap_real :
      ∑ a ∈ U, (rowDeg a : ℝ) = ∑ b ∈ B, (colCount b : ℝ) := by
    have : ((∑ a ∈ U, rowDeg a : ℕ) : ℝ) = ((∑ b ∈ B, colCount b : ℕ) : ℝ) := by
      exact_mod_cast hSwap
    push_cast at this; exact this
  -- Σ_{a ∈ U} rowDeg(a) ≥ ρ|U||B|.
  have hrow_sum_lb : ρ * (U.card : ℝ) * (B.card : ℝ) ≤ ∑ a ∈ U, (rowDeg a : ℝ) := by
    have hsum : ∑ _a ∈ U, ρ * (B.card : ℝ) ≤ ∑ a ∈ U, (rowDeg a : ℝ) :=
      Finset.sum_le_sum fun a haU ↦ hrowDeg_lb a haU
    have hconst : ∑ _a ∈ U, ρ * (B.card : ℝ) = (U.card : ℝ) * (ρ * (B.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    linarith
  have hcol_sum_lb : ρ * (U.card : ℝ) * (B.card : ℝ) ≤ ∑ b ∈ B, (colCount b : ℝ) := by
    rw [← hSwap_real]; exact hrow_sum_lb
  -- Rare columns contribute < (ρ/2)|U| each.
  have hrare_col : ∑ b ∈ B \ B', (colCount b : ℝ) ≤
      ((B \ B').card : ℝ) * ((ρ / 2) * (U.card : ℝ)) := by
    rw [show ((B \ B').card : ℝ) * ((ρ / 2) * (U.card : ℝ)) =
            ∑ _b ∈ B \ B', ((ρ / 2) * (U.card : ℝ)) from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [Finset.mem_sdiff, hB'_def, Finset.mem_filter] at hb
    have hnot := hb.2
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hb.1, le_of_lt hgt⟩
  have hrare_col' : ∑ b ∈ B \ B', (colCount b : ℝ) ≤
      (B.card : ℝ) * ((ρ / 2) * (U.card : ℝ)) := by
    have h : ((B \ B').card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := B) (t := B'))
    have hnn : 0 ≤ (ρ / 2) * (U.card : ℝ) := by
      have : 0 ≤ ρ / 2 := by linarith
      exact mul_nonneg this (le_of_lt hU_pos)
    have := mul_le_mul_of_nonneg_right h hnn
    linarith
  -- Split column-sum.
  have hcol_split : ∑ b ∈ B, (colCount b : ℝ) =
      (∑ b ∈ B', (colCount b : ℝ)) + ∑ b ∈ B \ B', (colCount b : ℝ) := by
    rw [← Finset.sum_sdiff hB'_sub]; ring
  have hpop_col_lb : (ρ / 2) * (U.card : ℝ) * (B.card : ℝ) ≤
      ∑ b ∈ B', (colCount b : ℝ) := by
    nlinarith [hcol_split, hcol_sum_lb, hrare_col']
  -- Σ over B' of colCount ≤ |B'| · |U|.
  have hcolCount_le : ∀ b, (colCount b : ℝ) ≤ (U.card : ℝ) := fun b ↦ by
    have h : (colCount b : ℕ) ≤ U.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast h
  have hpop_col_ub : ∑ b ∈ B', (colCount b : ℝ) ≤ (B'.card : ℝ) * (U.card : ℝ) := by
    rw [show (B'.card : ℝ) * (U.card : ℝ) = ∑ _b ∈ B', (U.card : ℝ) from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun b _ ↦ hcolCount_le b
  -- Divide through by |U|.
  have hB'_lb : (ρ / 2) * (B.card : ℝ) ≤ (B'.card : ℝ) := by
    have hchain : (ρ / 2) * (U.card : ℝ) * (B.card : ℝ) ≤
        (B'.card : ℝ) * (U.card : ℝ) := le_trans hpop_col_lb hpop_col_ub
    have hrew : (ρ / 2) * (U.card : ℝ) * (B.card : ℝ) =
        ((ρ / 2) * (B.card : ℝ)) * (U.card : ℝ) := by ring
    rw [hrew] at hchain
    exact le_of_mul_le_mul_right hchain hU_pos
  have hpop_col_prop : ∀ b ∈ B', (ρ / 2) * (U.card : ℝ) ≤ (colCount b : ℝ) := by
    intro b hb
    rw [hB'_def, Finset.mem_filter] at hb
    exact hb.2
  exact ⟨B', hB'_sub, hB'_lb, hpop_col_prop⟩

/--
**Witness for the DRC pointwise payoff (steps 1-4).** Internal helper.
Composes `graph_high_degree_subset_lb` (rare/popular row split) with
`graph_pair_dependentRandomChoice` (Fox-Sudakov 5.1 pair-DRC) and a Markov + rare/popular
column split.  Returns the four pieces needed by the pointwise count
step: a "core" set `U ⊆ A`, the "non-bad" refinement `A' ⊆ U`, the
"popular column" refinement `B' ⊆ B`, and the codegree threshold
`τ ≥ 0` that interpolates the bad-partner bound for `a ∈ A'` and the
final `(δ⁵/2¹²)|A|²` count.

The arithmetic identity `(δ⁵/2¹²)|A|² ≤ (δ/8)|U| · τ` is established
here (using `m := |Apop|`-relative density and `|U| · τ`-style
cancellation) so the count helper need not redo it.
-/
private lemma graph_dependentRandomChoice_payoff_pointwise_witness {G : Type*} [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ U A' B' : Finset G, ∃ τ : ℝ,
      U ⊆ A ∧ A' ⊆ U ∧ B' ⊆ B ∧
      0 ≤ τ ∧
      (δ / 4) * (A.card : ℝ) ≤ (U.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤ (δ / 8) * (U.card : ℝ) * τ ∧
      (∀ a ∈ A',
        ((U.filter fun a₁ ↦
          ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
          ≤ (δ / 8) * (U.card : ℝ)) ∧
      (∀ b ∈ B',
        (δ / 4) * (U.card : ℝ) ≤
          ((U.filter fun a₁ ↦ (a₁, b) ∈ E).card : ℝ)) := by
  classical
  -- Cardinality positivity.
  have hApos : 0 < A.card := hA.card_pos
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := le_of_lt hA_real_pos
  have hBcard_nat : B.card = A.card := hAB.symm
  have hB_real_eq : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hBcard_nat
  have hB_real_pos : (0 : ℝ) < (B.card : ℝ) := by rw [hB_real_eq]; exact hA_real_pos
  have hB : B.Nonempty := by
    rw [← Finset.card_pos]; rw [hBcard_nat]; exact hApos
  -- δ bounds.
  have hδ_nn : 0 ≤ δ := le_of_lt hδ_pos
  -- Step 1: apply rare/popular row split.
  obtain ⟨hApop_lb, hEpop_lb⟩ :=
    graph_high_degree_subset_lb δ hδ_pos hδ_le A B hA hAB E hE_sub hE_dense
  -- Define A₁ (popular rows) and E₁ (edges with popular first coord).
  set A₁ : Finset G := A.filter (fun a ↦
    (δ / 2) * (B.card : ℝ) ≤ ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ)) with hA₁_def
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  -- |A₁| ≥ (δ/2)|A| > 0, so A₁ is nonempty.
  have hA₁_card_pos : (0 : ℝ) < (A₁.card : ℝ) := by
    have : 0 < (δ / 2) * (A.card : ℝ) := by positivity
    linarith
  have hA₁_card_pos_nat : 0 < A₁.card := by exact_mod_cast hA₁_card_pos
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp hA₁_card_pos_nat
  set E₁ : Finset (G × G) := E.filter (fun p ↦ p.1 ∈ A₁) with hE₁_def
  have hE₁_sub_E : E₁ ⊆ E := Finset.filter_subset _ _
  -- E₁ characterisation: edges with first coord in A₁.
  have hE₁_iff : ∀ p, p ∈ E₁ ↔ p ∈ E ∧ p.1 ∈ A₁ := fun p ↦ by
    simp [E₁, Finset.mem_filter]
  -- E₁ ⊆ A₁ ×ˢ B.
  have hE₁_sub : E₁ ⊆ A₁ ×ˢ B := by
    intro p hp
    rw [hE₁_iff] at hp
    obtain ⟨hpE, hpA₁⟩ := hp
    have hpAB := hE_sub hpE
    rw [Finset.mem_product] at hpAB ⊢
    exact ⟨hpA₁, hpAB.2⟩
  -- The edge count for E₁: this matches the popular-edge form of `graph_high_degree_subset_lb`.
  -- |E₁| = |E.filter (popular first coord)| ≥ (δ/2)·|A|·|B|.
  have hE₁_card_lb : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (E₁.card : ℝ) := by
    -- The popular-edge filter from `graph_high_degree_subset_lb` matches E₁:
    --   E.filter (popular p.1) = E.filter (p.1 ∈ A₁)
    have hfilter_eq :
        E.filter (fun p : G × G ↦
          (δ / 2) * (B.card : ℝ) ≤ ((B.filter (fun b ↦ (p.1, b) ∈ E)).card : ℝ)) = E₁ := by
      ext p
      simp only [E₁, Finset.mem_filter, hA₁_def]
      constructor
      · rintro ⟨hpE, hpop⟩
        have hpAB := hE_sub hpE
        rw [Finset.mem_product] at hpAB
        exact ⟨hpE, hpAB.1, hpop⟩
      · rintro ⟨hpE, _, hpop⟩
        exact ⟨hpE, hpop⟩
    rw [← hfilter_eq]; exact hEpop_lb
  -- Step 2: invoke graph_pair_dependentRandomChoice on (A₁, B, E₁) with density c₀ = (δ/2)|A|/|A₁|.
  set m : ℝ := (A₁.card : ℝ) with hm_def
  have hm_pos : 0 < m := hA₁_card_pos
  have hm_le_A : m ≤ (A.card : ℝ) := by
    have : (A₁.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hA₁_sub
    exact this
  -- Density c₀ for pair-DRC: c₀ * m * |B| = (δ/2) * |A| * |B|.
  set c₀ : ℝ := (δ / 2) * (A.card : ℝ) / m with hc₀_def
  have hc₀_pos : 0 < c₀ := by
    have hnum : 0 < (δ / 2) * (A.card : ℝ) := by positivity
    exact div_pos hnum hm_pos
  -- c₀ ≤ 1, because (δ/2)|A| ≤ m (= |A₁|).
  have hc₀_le_one : c₀ ≤ 1 := by
    rw [hc₀_def]
    rw [div_le_one hm_pos]
    exact hApop_lb
  -- c₀ * |A₁| = (δ/2) * |A|.
  have hc₀_mul_m : c₀ * m = (δ / 2) * (A.card : ℝ) := by
    rw [hc₀_def]; field_simp
  -- Density hypothesis for graph_pair_dependentRandomChoice.
  have hF_dense_drc : c₀ * (A₁.card : ℝ) * (B.card : ℝ) ≤ (E₁.card : ℝ) := by
    have : c₀ * (A₁.card : ℝ) * (B.card : ℝ) = (δ / 2) * (A.card : ℝ) * (B.card : ℝ) := by
      rw [show (A₁.card : ℝ) = m from rfl]; rw [hc₀_mul_m]
    rw [this]; exact hE₁_card_lb
  -- ε = δ/16.
  set ε : ℝ := δ / 16 with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_le_one : ε ≤ 1 := by
    rw [hε_def]; linarith
  -- Invoke graph_pair_dependentRandomChoice.
  obtain ⟨U, hU_sub_A₁, hU_card_lb_drc, hbad_card_le⟩ :=
    graph_pair_dependentRandomChoice A₁ B hA₁_ne hB E₁ hE₁_sub c₀ hc₀_pos hc₀_le_one hF_dense_drc
      ε hε_pos hε_le_one
  have hU_sub : U ⊆ A := hU_sub_A₁.trans hA₁_sub
  -- (c₀/2) * |A₁| = (δ/4) * |A|.
  have hU_card_lb : (δ / 4) * (A.card : ℝ) ≤ (U.card : ℝ) := by
    have heq : c₀ / 2 * (A₁.card : ℝ) = (δ / 4) * (A.card : ℝ) := by
      have := hc₀_mul_m
      rw [show (A₁.card : ℝ) = m from rfl]
      linarith
    linarith [hU_card_lb_drc, heq]
  have hU_card_pos : (0 : ℝ) < (U.card : ℝ) := by
    have : 0 < (δ / 4) * (A.card : ℝ) := by positivity
    linarith
  have hU_card_pos_nat : 0 < U.card := by exact_mod_cast hU_card_pos
  have hU_ne : U.Nonempty := Finset.card_pos.mp hU_card_pos_nat
  -- τ_drc = (ε * c₀²/2) * |B|.  Goal `τ := τ_drc`.
  set τ : ℝ := (ε * c₀ ^ 2 / 2) * (B.card : ℝ) with hτ_def
  have hτ_nn : 0 ≤ τ := by
    rw [hτ_def]
    have h1 : 0 ≤ ε * c₀ ^ 2 / 2 := by positivity
    have h2 : (0 : ℝ) ≤ (B.card : ℝ) := le_of_lt hB_real_pos
    exact mul_nonneg h1 h2
  -- The arithmetic identity: (δ⁵/2¹²)|A|² ≤ (δ/8) · |U| · τ.
  -- We use: (δ/8)|U| ≥ (δ/8)(δ/4)|A| = δ²/32 · |A|, and τ ≥ ?
  -- Key: τ = (δ/16)·c₀²/2·|B| = (δ/32)·c₀²·|A|.
  -- And c₀² · |A₁|² = (δ/2)² · |A|², so c₀² = δ²|A|²/(4·m²).
  -- Hence τ · m² = (δ/32) · (δ²/4) · |A|³ = δ³|A|³/128.
  -- Want: (δ/8)|U| · τ ≥ (δ⁵/2¹²)|A|².
  -- Using |U| ≥ (δ/4)|A| and τ ≥ (δ³/2⁷)|A| (since m ≤ |A|, so |A|³/m² ≥ |A|).
  have hτ_lb : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) ≤ τ := by
    -- τ = (δ/16) · c₀² / 2 · |B| = (δ/32) · c₀² · |A|.
    -- c₀ · m = (δ/2)|A|, so c₀² · m² = δ²|A|²/4.
    -- τ · m² = (δ/32) · δ²|A|²/4 · |A| = δ³|A|³/128.
    -- τ = δ³|A|³ / (128 m²).  Since m ≤ |A|: τ ≥ δ³|A|/128.
    have hc₀sq : c₀ ^ 2 * m ^ 2 = ((δ / 2) * (A.card : ℝ)) ^ 2 := by
      have h := hc₀_mul_m
      calc c₀ ^ 2 * m ^ 2 = (c₀ * m) ^ 2 := by ring
        _ = ((δ / 2) * (A.card : ℝ)) ^ 2 := by rw [h]
    have hm_sq_pos : 0 < m ^ 2 := by positivity
    have hm_sq_le : m ^ 2 ≤ (A.card : ℝ) ^ 2 := by
      have hm_nn : 0 ≤ m := le_of_lt hm_pos
      exact pow_le_pow_left₀ hm_nn hm_le_A 2
    -- τ * m² = (ε * c₀²/2) * |B| * m² = (ε / 2) * (c₀² · m²) * |B|
    --        = (δ / 32) * ((δ/2)|A|)² * |A| = δ³|A|³/128.
    have hτ_m_sq : τ * m ^ 2 = δ ^ 3 / 128 * (A.card : ℝ) ^ 3 := by
      have : τ = (ε * c₀ ^ 2 / 2) * (B.card : ℝ) := hτ_def
      rw [this, hB_real_eq, hε_def]
      have : (δ / 16 * c₀ ^ 2 / 2) * (A.card : ℝ) * m ^ 2
          = (δ / 32) * (c₀ ^ 2 * m ^ 2) * (A.card : ℝ) := by ring
      rw [this, hc₀sq]
      ring
    -- (δ³/2⁷)|A| · m² ≤ τ · m² ↔ (δ³/2⁷)|A| ≤ τ if m² > 0.
    -- Use (δ³/2⁷)|A| · m² ≤ (δ³/2⁷)|A| · |A|² = (δ³/128)|A|³ = τ · m².
    have hineq : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * m ^ 2 ≤ τ * m ^ 2 := by
      rw [hτ_m_sq]
      have : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * m ^ 2 ≤
            (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * (A.card : ℝ) ^ 2 := by
        have hLcoeff_nn : 0 ≤ (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hm_sq_le hLcoeff_nn
      have heq2 : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * (A.card : ℝ) ^ 2 =
          δ ^ 3 / 128 * (A.card : ℝ) ^ 3 := by ring
      linarith
    exact le_of_mul_le_mul_right hineq hm_sq_pos
  -- Now establish the bound (δ⁵/2¹²)|A|² ≤ (δ/8)|U| · τ via
  -- (δ/8)|U| ≥ (δ/8)(δ/4)|A| = δ²/32 · |A| and τ ≥ δ³/128 · |A|, product ≥ δ⁵|A|²/2¹².
  have hUτ_bound : (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤ (δ / 8) * (U.card : ℝ) * τ := by
    have h1 : (δ / 8) * ((δ / 4) * (A.card : ℝ)) ≤ (δ / 8) * (U.card : ℝ) := by
      have h8 : (0 : ℝ) ≤ δ / 8 := by linarith
      exact mul_le_mul_of_nonneg_left hU_card_lb h8
    have h2 : (δ / 8) * ((δ / 4) * (A.card : ℝ)) * ((δ ^ 3 / 2 ^ 7) * (A.card : ℝ)) ≤
        (δ / 8) * (U.card : ℝ) * τ := by
      have hLHS_nn : 0 ≤ (δ / 8) * ((δ / 4) * (A.card : ℝ)) := by positivity
      have hLHS_nn' : 0 ≤ (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) := by positivity
      exact mul_le_mul h1 hτ_lb hLHS_nn' (le_trans hLHS_nn h1)
    have hrew : (δ / 8) * ((δ / 4) * (A.card : ℝ)) * ((δ ^ 3 / 2 ^ 7) * (A.card : ℝ)) =
        (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 := by ring
    linarith
  -- Bad-pair count in U using the E-codegree.  It is bounded by the E₁-bad count from
  -- graph_pair_dependentRandomChoice, since codeg_E ≥ codeg_{E₁}.
  have hbadCountE : (((U ×ˢ U).filter fun p : G × G ↦
      ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ).card : ℝ)
    ≤ ε * (U.card : ℝ) ^ 2 := by
    -- Pointwise: codeg_E(p) < τ ⟹ codeg_{E₁}(p) ≤ codeg_E(p) < τ.
    have hbadE_sub : ((U ×ˢ U).filter fun p : G × G ↦
          ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ) ⊆
        ((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) < τ) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hsub : (B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
                  (B.filter (fun y ↦ (p.2, y) ∈ E₁)) ⊆
                  B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E) := by
        intro y hy
        simp only [Finset.mem_inter, Finset.mem_filter] at hy
        simp only [Finset.mem_filter]
        exact ⟨hy.1.1, hE₁_sub_E hy.1.2, hE₁_sub_E hy.2.2⟩
      have hcard : (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
          (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) ≤
          ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith [hp.2]
    have h := Finset.card_le_card hbadE_sub
    have hreal : (((U ×ˢ U).filter fun p : G × G ↦
          ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ).card : ℝ) ≤
        (((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) < τ).card : ℝ) := by
      exact_mod_cast h
    -- `τ = (ε * c₀ ^ 2 / 2) * (B.card : ℝ)` by definition; substitute.
    have hfilter_eq :
        ((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) < τ) =
        ((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) <
          (ε * c₀ ^ 2 / 2) * (B.card : ℝ)) := by rfl
    rw [hfilter_eq] at hreal
    linarith
  -- Apply Markov refinement helper.
  obtain ⟨A', hA'_sub_U, hA'_half, hA'_prop⟩ :=
    graph_dependentRandomChoice_markov_refinement (G := G) B U E τ ε hε_pos hU_card_pos hbadCountE
  -- `hA'_half`: (1 - 1/2) * |U| ≤ |A'|, i.e. |U|/2 ≤ |A'|.
  -- `hA'_prop`: ∀ a ∈ A', ((badPartner a).card : ℝ) ≤ 2ε|U| = (δ/8)|U|.
  -- So we get the (δ/8)|U| bound directly: 2 * (δ/16) = δ/8.
  have htwo_eps : (2 : ℝ) * ε = δ / 8 := by rw [hε_def]; ring
  have hA'_prop_clean : ∀ a ∈ A',
      ((U.filter fun a₁ ↦
        ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
        ≤ (δ / 8) * (U.card : ℝ) := by
    intro a ha
    have h := hA'_prop a ha
    have hrew : (2 * ε * (U.card : ℝ)) = (δ / 8) * (U.card : ℝ) := by
      rw [show (2 * ε * (U.card : ℝ)) = 2 * ε * (U.card : ℝ) from rfl, htwo_eps]
    linarith [hrew]
  -- |A'| ≥ |U|/2 ≥ (δ/8)|A|.
  have hA'_card_lb : (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have h1 : (δ / 8) * (A.card : ℝ) ≤ (U.card : ℝ) / 2 := by linarith [hU_card_lb]
    have : (1 - 1 / 2) * (U.card : ℝ) = (U.card : ℝ) / 2 := by ring
    linarith [hA'_half, this]
  -- Step 4: popular columns via `graph_dependentRandomChoice_popular_columns`.
  -- Row-degree lower bound for a ∈ U (which is ⊆ A₁): rowDeg_E(a) ≥ (δ/2)|B|.
  have hrowDeg_lb : ∀ a ∈ U, (δ / 2) * (B.card : ℝ) ≤
      ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ) := by
    intro a haU
    have haA₁ : a ∈ A₁ := hU_sub_A₁ haU
    rw [hA₁_def, Finset.mem_filter] at haA₁
    exact haA₁.2
  -- δ/2 > 0 and ≤ 1 since δ ≤ 1.
  have hρ_pos : (0 : ℝ) < δ / 2 := by positivity
  have hρ_le : δ / 2 ≤ 1 := by linarith
  obtain ⟨B', hB'_sub, hB'_lb_drc, hpopCol⟩ :=
    graph_dependentRandomChoice_popular_columns (G := G) A B hAB E hE_sub U hU_sub hU_card_pos
      (δ / 2) hρ_pos hρ_le hrowDeg_lb
  -- (δ/2)/2 = δ/4. So |B'| ≥ (δ/4)|B| = (δ/4)|A| ≥ (δ/8)|A|.
  have hB'_card_lb : (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) := by
    have h3 : (δ / 8) * (A.card : ℝ) ≤ (δ / 4) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hA_nn
    have hquarter_eq : (δ / 2) / 2 * (B.card : ℝ) = (δ / 4) * (A.card : ℝ) := by
      rw [hB_real_eq]; ring
    linarith [hB'_lb_drc, hquarter_eq]
  -- Popular-column property: for b ∈ B', (δ/4)|U| ≤ |{a ∈ U : (a, b) ∈ E}|.
  have hpopCol_clean : ∀ b ∈ B', (δ / 4) * (U.card : ℝ) ≤
      ((U.filter fun a ↦ (a, b) ∈ E).card : ℝ) := by
    intro b hb
    have h := hpopCol b hb
    have hrew : (δ / 2) / 2 * (U.card : ℝ) = (δ / 4) * (U.card : ℝ) := by ring
    linarith [hrew]
  refine ⟨U, A', B', τ, hU_sub, hA'_sub_U, hB'_sub, hτ_nn, hU_card_lb,
    hA'_card_lb, hB'_card_lb, hUτ_bound, hA'_prop_clean, hpopCol_clean⟩

/--
**Pointwise count helper (step 5).** Given the witness from
`graph_dependentRandomChoice_payoff_pointwise_witness`, partition the path-3 Finset
`(B ×ˢ A).filter ((a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E)` by the
second coordinate `q.2 = a₁ ∈ U`. For `a₁` that is a popular neighbour of
`b` and a non-bad partner of `a`, the corresponding fiber has cardinality
`≥ τ`. There are at least `(δ/8)|U|` such `a₁`, giving the final bound
`(δ/8)|U| · τ ≥ (δ⁵/2¹²)|A|²`.
-/
private lemma graph_dependentRandomChoice_payoff_pointwise_count {G : Type*} [DecidableEq G]
    (δ : ℝ) (A B : Finset G) (E : Finset (G × G)) (U A' B' : Finset G) (τ : ℝ)
    (hU_sub : U ⊆ A) (_hA'_sub_U : A' ⊆ U) (_hB'_sub : B' ⊆ B)
    (hτ_nn : 0 ≤ τ)
    (hUτ_bound : (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤ (δ / 8) * (U.card : ℝ) * τ)
    (hbadPartner : ∀ a ∈ A',
      ((U.filter fun a₁ ↦
        ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
        ≤ (δ / 8) * (U.card : ℝ))
    (hpopCol : ∀ b ∈ B',
      (δ / 4) * (U.card : ℝ) ≤
        ((U.filter fun a₁ ↦ (a₁, b) ∈ E).card : ℝ))
    (a : G) (ha : a ∈ A') (b : G) (hb : b ∈ B') :
    (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤
      (((B ×ˢ A).filter fun q : G × G ↦
        (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
  classical
  -- "Popular neighbours of b in U" and "non-bad partners of a in U".
  set Nb : Finset G := U.filter (fun a₁ ↦ (a₁, b) ∈ E) with hNb_def
  set Bad : Finset G := U.filter (fun a₁ ↦
    ((B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card : ℝ) < τ) with hBad_def
  have hNb_lb : (δ / 4) * (U.card : ℝ) ≤ (Nb.card : ℝ) := hpopCol b hb
  have hBad_ub : (Bad.card : ℝ) ≤ (δ / 8) * (U.card : ℝ) := hbadPartner a ha
  -- Good := Nb \ Bad.  |Good| ≥ |Nb| - |Bad| ≥ (δ/8)|U|.
  set Good : Finset G := Nb \ Bad with hGood_def
  have hGood_sub_Nb : Good ⊆ Nb := Finset.sdiff_subset
  have hNb_sub_U : Nb ⊆ U := Finset.filter_subset _ _
  have hGood_sub_U : Good ⊆ U := hGood_sub_Nb.trans hNb_sub_U
  have hGood_card_lb : (δ / 8) * (U.card : ℝ) ≤ (Good.card : ℝ) := by
    -- |Nb \ Bad| ≥ |Nb| - |Bad|, via Nb ⊆ (Nb \ Bad) ∪ Bad.
    have hUnion : Nb ⊆ (Nb \ Bad) ∪ Bad := by
      intro x hx
      by_cases hxBad : x ∈ Bad
      · exact Finset.mem_union_right _ hxBad
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxBad⟩)
    have h1 : Nb.card ≤ ((Nb \ Bad) ∪ Bad).card := Finset.card_le_card hUnion
    have h2 : ((Nb \ Bad) ∪ Bad).card ≤ (Nb \ Bad).card + Bad.card :=
      Finset.card_union_le _ _
    have hreal : (Nb.card : ℝ) ≤ ((Nb \ Bad).card : ℝ) + (Bad.card : ℝ) := by
      have : (Nb.card : ℕ) ≤ (Nb \ Bad).card + Bad.card := le_trans h1 h2
      exact_mod_cast this
    have hGood_card_eq : ((Nb \ Bad).card : ℝ) = (Good.card : ℝ) := by
      rw [hGood_def]
    linarith [hreal, hNb_lb, hBad_ub, hGood_card_eq]
  -- For each a₁ ∈ Good: (a₁, b) ∈ E and codeg_E(a, a₁) ≥ τ.
  have hGood_codeg : ∀ a₁ ∈ Good,
      τ ≤ ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) ∧ (a₁, b) ∈ E := by
    intro a₁ ha₁
    rw [hGood_def, Finset.mem_sdiff, hNb_def, Finset.mem_filter, hBad_def,
      Finset.mem_filter] at ha₁
    obtain ⟨⟨ha₁U, ha₁bE⟩, hnotBad⟩ := ha₁
    refine ⟨?_, ha₁bE⟩
    by_contra hlt
    push Not at hlt
    exact hnotBad ⟨ha₁U, hlt⟩
  -- Path Finset of interest.
  set paths : Finset (G × G) := (B ×ˢ A).filter fun q : G × G ↦
    (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E with hpaths_def
  -- Fiber over the second coordinate: for each a₁, witness pairs (b₁, a₁).
  set fiber : G → Finset (G × G) := fun a₁ ↦
    (B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).image (fun b₁ ↦ (b₁, a₁))
    with hfiber_def
  -- fiber a₁ has the same cardinality as the inner filter (image of an injection).
  have hfiber_card : ∀ a₁,
      (fiber a₁).card = (B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card := by
    intro a₁
    rw [hfiber_def]
    apply Finset.card_image_of_injective
    intro x y hxy
    exact (Prod.mk.injEq _ _ _ _).mp hxy |>.1
  -- For a₁ ∈ Good, fiber a₁ ⊆ paths.
  have hfiber_sub : ∀ a₁ ∈ Good, fiber a₁ ⊆ paths := by
    intro a₁ ha₁ p hp
    rw [hfiber_def, Finset.mem_image] at hp
    obtain ⟨b₁, hb₁, hpeq⟩ := hp
    rw [Finset.mem_filter] at hb₁
    obtain ⟨hb₁B, habE, ha₁b₁E⟩ := hb₁
    have ha₁U : a₁ ∈ U := hGood_sub_U ha₁
    have ha₁A : a₁ ∈ A := hU_sub ha₁U
    obtain ⟨_, ha₁bE⟩ := hGood_codeg a₁ ha₁
    rw [hpaths_def, Finset.mem_filter, Finset.mem_product]
    rw [← hpeq]
    exact ⟨⟨hb₁B, ha₁A⟩, habE, ha₁b₁E, ha₁bE⟩
  -- Pairwise disjointness of fibers (different a₁ → different second coord).
  have hfiber_disjoint : (Good : Set G).PairwiseDisjoint fiber := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro p hpx hpy
    rw [hfiber_def, Finset.mem_image] at hpx hpy
    obtain ⟨bx, _, hpx_eq⟩ := hpx
    obtain ⟨by_, _, hpy_eq⟩ := hpy
    have hsnd : p.2 = x := by rw [← hpx_eq]
    have hsnd' : p.2 = y := by rw [← hpy_eq]
    exact hxy (hsnd.symm.trans hsnd')
  -- |⋃_{a₁ ∈ Good} fiber a₁| = Σ_{a₁ ∈ Good} |fiber a₁|.
  have hbiUnion_card : (Good.biUnion fiber).card = ∑ a₁ ∈ Good, (fiber a₁).card := by
    exact Finset.card_biUnion (fun x hx y hy hxy ↦ hfiber_disjoint hx hy hxy)
  -- The biUnion is contained in paths.
  have hbiUnion_sub : Good.biUnion fiber ⊆ paths := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨a₁, ha₁, hp⟩ := hp
    exact hfiber_sub a₁ ha₁ hp
  have hcard_path_lb : (∑ a₁ ∈ Good, (fiber a₁).card : ℕ) ≤ paths.card := by
    calc (∑ a₁ ∈ Good, (fiber a₁).card : ℕ)
        = (Good.biUnion fiber).card := hbiUnion_card.symm
      _ ≤ paths.card := Finset.card_le_card hbiUnion_sub
  have hcard_path_lb_real : (∑ a₁ ∈ Good, ((fiber a₁).card : ℝ)) ≤ (paths.card : ℝ) := by
    have h : ((∑ a₁ ∈ Good, (fiber a₁).card : ℕ) : ℝ) ≤ (paths.card : ℝ) := by
      exact_mod_cast hcard_path_lb
    push_cast at h; exact h
  -- Σ_{a₁ ∈ Good} |fiber a₁| ≥ |Good| · τ.
  have hsum_lb : (Good.card : ℝ) * τ ≤ ∑ a₁ ∈ Good, ((fiber a₁).card : ℝ) := by
    rw [show (Good.card : ℝ) * τ = ∑ _a₁ ∈ Good, τ from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a₁ ha₁ ↦ ?_
    have hcard := hfiber_card a₁
    have hcodeg := (hGood_codeg a₁ ha₁).1
    have : ((fiber a₁).card : ℝ) =
        ((B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card : ℝ) := by
      exact_mod_cast hcard
    rw [this]
    exact hcodeg
  -- Combine: paths ≥ |Good| · τ ≥ (δ/8)|U| · τ ≥ (δ⁵/2¹²)|A|².
  have hGood_τ : (δ / 8) * (U.card : ℝ) * τ ≤ (Good.card : ℝ) * τ :=
    mul_le_mul_of_nonneg_right hGood_card_lb hτ_nn
  linarith [hUτ_bound, hGood_τ, hsum_lb, hcard_path_lb_real]

/--
**DRC payoff: pointwise path-3 count.** Given the pair-DRC witness `U ⊆ A`
(from `graph_pair_dependentRandomChoice`), define the "non-bad" set
`A' := { a ∈ U : few a' ∈ U with codegree < (δ³/2⁷) n }` and the "popular"
set `B' := { b ∈ B : (δ/4) |U| ≤ |N_U(b)| }`. For `a ∈ A'`, `b ∈ B'`, the
length-3 path count `P(a, b) ≥ (δ⁵ / 2¹²) n²`.

Proof: of the `(δ/4)|U|` vertices in `U ∩ N(b)`, at most `(δ/8)|U|` are bad
partners of `a`, leaving `≥ (δ/8)|U|` non-bad partners `a₁`. Each non-bad
partner has `|N(a) ∩ N(a₁)| ≥ (δ³/2⁷) n` choices of `b₁`. Total:
`P(a, b) ≥ (δ/8)|U| · (δ³/2⁷) n ≥ (δ/8)(δ/4)n · (δ³/128) n = (δ⁵/2¹²) n²`.
-/
lemma graph_dependentRandomChoice_payoff_pointwise {G : Type*} [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
  classical
  obtain ⟨U, A', B', τ, hU_sub, hA'_sub_U, hB'_sub, hτ_nn, _hU_card, hA'_card,
    hB'_card, hUτ_bound, hbadPartner, hpopCol⟩ :=
    graph_dependentRandomChoice_payoff_pointwise_witness δ hδ_pos hδ_le A B hA hAB E hE_sub hE_dense
  refine ⟨A', B', hA'_sub_U.trans hU_sub, hB'_sub, hA'_card, hB'_card, ?_⟩
  intro a ha b hb
  exact graph_dependentRandomChoice_payoff_pointwise_count δ A B E U A' B' τ hU_sub hA'_sub_U hB'_sub
    hτ_nn hUτ_bound hbadPartner hpopCol a ha b hb

/--
**Dense bipartite graph has a pointwise length-3 path rectangle (Fox-Sudakov
Lemma 5.2 / Tao-Vu Cor. 6.20).** Given a bipartite graph `E ⊆ A ×ˢ B` of density
`≥ δ` (with `|A| = |B|`), there exist subsets `A' ⊆ A`, `B' ⊆ B` of cardinality
`≥ (δ / 8) · |A|` such that *every* pair `(a, b) ∈ A' × B'` admits at least
`(δ^5 / 2^12) · |A|^2` length-3 paths `a — b₁ — a₁ — b` in `E`. The path
multiplicity is **pointwise**, not averaged — this is what makes the bound
linear when fed into the triple-rep count.

Proof: dependent random choice (as implemented). (1) Restrict to the popular
rows `A₁ := {a : deg_E(a) ≥ (δ/2)|B|}` and edges `E₁` out of them; `E₁` still
has density `≥ δ/2`. (2) Pair-DRC (Fox-Sudakov 5.1): pick a *column* vertex
`v ∈ B` uniformly and set the core `U := N_{E₁}(v) ⊆ A₁ ⊆ A`; by Cauchy-Schwarz
a positive fraction of `v` give both `|U| ≥ (δ/4)|A|` and few "bad" ordered
pairs `(a, a') ∈ U × U` of low codegree `|N(a) ∩ N(a')| < τ`. (3) `A' ⊆ U` is
the Markov refinement to vertices with `≤ (δ/8)|U|` bad partners in `U`; (4)
`B' ⊆ B` is the popular columns, those with `≥ (δ/4)|U|` neighbors inside `U`.
The high pointwise codegree on `A'` combined with `B'`'s density in `U` forces
`≥ (δ⁵/2¹²)|A|²` length-3 paths through every `(a, b) ∈ A' × B'`. References:
Fox-Sudakov, *Dependent Random Choice* (2011), Lemma 5.2; Tao-Vu, *Additive
Combinatorics*, §6.4, Cor. 6.20.
-/
lemma dense_bipartite_has_path3_rectangle {G : Type*} [AddCommGroup G] [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (δ^5 / 2^12) * (A.card : ℝ)^2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
  classical
  -- The Fox-Sudakov DRC payload is packaged in `graph_dependentRandomChoice_payoff_pointwise`,
  -- which assembles `graph_pair_dependentRandomChoice`, `graph_high_degree_subset_lb`, and the
  -- final pointwise path-3 count step (see those lemmas for the breakdown).
  exact graph_dependentRandomChoice_payoff_pointwise δ hδ_pos hδ_le A B hA hAB E hE_sub hE_dense

end Erdos101AlphabetPath

/- An extremal subconfiguration for partitions of a linear family of four-point lines. -/
noncomputable section
namespace Erdos101PartitionCore
open Finset Erdos101AlphabetBlocks
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem blocks_mono {A B : Finset V} (sub : A⊆B) (k : ℕ) : blocks k A⊆blocks k B := by
  intro e he; obtain ⟨ea,sz,col⟩:=mem_blocks.mp he; exact mem_blocks.mpr ⟨ea.trans sub,sz,col⟩

theorem block_unique {S e f : Finset V} (cap : (blocks 5 S).card=0)
    (he : e∈blocks 4 S) (hf : f∈blocks 4 S) {p q : V} (pe : p∈e) (qe : q∈e)
    (pf : p∈f) (qf : q∈f) (ne : p≠q) : e=f := by
  obtain ⟨es,ec,ce⟩:=mem_blocks.mp he; obtain ⟨fs,fc,cf⟩:=mem_blocks.mp hf
  have line (x : V) (hx : x∈e∪f) : x∈line[ℝ,p,q] := by
    rcases mem_union.mp hx with h|h
    · exact ce.mem_affineSpan_of_mem_of_ne pe qe h ne
    · exact cf.mem_affineSpan_of_mem_of_ne pf qf h ne
  have size : (e∪f).card≤4 := by
    by_contra! big
    obtain ⟨T,sub,sz⟩:=exists_subset_card_eq big
    have h : T∈blocks 5 S := mem_blocks.mpr ⟨sub.trans (union_subset es fs),sz,
      line_collinear (fun x hx => line x (sub hx))⟩
    rw [card_eq_zero.mp cap] at h; exact notMem_empty _ h
  exact (eq_of_subset_of_card_le subset_union_left (size.trans_eq ec.symm)).trans
    (eq_of_subset_of_card_le subset_union_right (size.trans_eq fc.symm)).symm

/-- A set containing at least two points of each selected line has at least
as many ordered pairs as selected lines. -/
theorem pair_bound {S : Finset V} (cap : (blocks 5 S).card=0) (T : Finset V) (E : Finset (Finset V))
    (all : E⊆blocks 4 S) (two : ∀e∈E,2≤(e∩T).card) : E.card≤T.card^2 := by
  choose p hp q hq diff using (fun e : E => one_lt_card.mp (two e.val e.property))
  let pair (e : E) := (p e,q e)
  have inj : Function.Injective pair := by
    intro e f eq; apply Subtype.ext
    have pp : p e=p f := congrArg Prod.fst eq
    have qq : q e=q f := congrArg Prod.snd eq
    exact block_unique cap (all e.property) (all f.property) (mem_inter.mp (hp e)).1 (mem_inter.mp (hq e)).1
      (pp ▸ (mem_inter.mp (hp f)).1) (qq ▸ (mem_inter.mp (hq f)).1) (diff e)
  have sub : univ.image pair⊆T ×ˢ T := by
    intro w hw; obtain ⟨e,_,rfl⟩:=mem_image.mp hw
    exact mem_product.mpr ⟨(mem_inter.mp (hp e)).2,(mem_inter.mp (hq e)).2⟩
  simpa [card_image_of_injective _ inj,pow_two] using card_le_card sub

def flat (A F : Finset V) := ∀e∈blocks 4 A,¬e⊆F → 2≤(e\F).card

theorem loss {S A F : Finset V} (cap : (blocks 5 S).card=0) (asub : A⊆S) (fs : F⊆A)
    (fl : flat A F) : (blocks 4 A).card≤(blocks 4 F).card+(A\F).card^2 := by
  let E:=blocks 4 A\blocks 4 F
  have le : E.card≤(A\F).card^2 := by
    apply pair_bound cap _ E ((sdiff_subset).trans (blocks_mono asub 4))
    intro e he; obtain ⟨ea,out⟩:=mem_sdiff.mp he
    obtain ⟨sub,sz,col⟩:=mem_blocks.mp ea
    have missing : ¬e⊆F := fun h => out (mem_blocks.mpr ⟨h,sz,col⟩)
    refine (fl e ea missing).trans (card_le_card ?_)
    intro x hx; obtain ⟨xe,xf⟩:=mem_sdiff.mp hx
    exact mem_inter.mpr ⟨xe,mem_sdiff.mpr ⟨sub xe,xf⟩⟩
  have total:=card_sdiff_add_card_eq_card (blocks_mono fs 4)
  change E.card+(blocks 4 F).card=(blocks 4 A).card at total
  omega

theorem square_bound {S B : Finset V} (cap : (blocks 5 S).card=0) (bs : B⊆S) :
    (blocks 4 B).card≤B.card^2 := by
  apply pair_bound cap B _ (blocks_mono bs 4)
  intro e he; obtain ⟨eb,sz,_⟩:=mem_blocks.mp he; rw [inter_eq_left.mpr eb,sz]; decide

def mass (B : Finset V) : ℝ := (blocks 4 B).card

/-- The extremizer of a density with a linear cost satisfies a uniform
quadratic upper bound on all subconfigurations, with equality on itself. -/
theorem extremizer (S : Finset V) (nonempty : S.Nonempty) (δ : ℝ) (pos : 0<δ)
    (dense : δ*(S.card:ℝ)^2≤ mass S) :
    ∃A⊆S,∃q : ℝ, δ/2≤q ∧ A.Nonempty ∧
      mass A=q*(A.card:ℝ)^2+(δ*S.card/2)*A.card ∧
      ∀B⊆S,mass B≤q*(B.card:ℝ)^2+(δ*S.card/2)*B.card := by
  let h:=δ*S.card/2
  let score (B : Finset V) := (mass B-h*B.card)/(B.card:ℝ)^2
  obtain ⟨A,hA,best⟩:=S.powerset.exists_max_image score ⟨S,mem_powerset.mpr (Subset.refl _)⟩
  have sn : (0:ℝ)<S.card := Nat.cast_pos.mpr nonempty.card_pos
  have qs : δ/2≤ score S := by
    apply (le_div_iff₀ (sq_pos_of_pos sn)).mpr; dsimp [h]; nlinarith only [dense]
  have high:=qs.trans (best S (mem_powerset.mpr (Subset.refl _)))
  have an : A.Nonempty := by
    by_contra! emp
    rw [emp] at high; simp [score] at high; linarith
  have ar : (0:ℝ)<A.card:=Nat.cast_pos.mpr an.card_pos
  refine ⟨A,mem_powerset.mp hA,score A,high,an,?_,?_⟩
  · dsimp only [score]; field_simp [ne_of_gt ar]; dsimp [h]; ring
  · intro B bs; by_cases bn : B.Nonempty
    · have br : (0:ℝ)<B.card:=Nat.cast_pos.mpr bn.card_pos
      have le:=(div_le_iff₀ (sq_pos_of_pos br)).mp (best B (mem_powerset.mpr bs))
      change mass B-h*B.card≤ score A*(B.card:ℝ)^2 at le; change mass B≤ score A*(B.card:ℝ)^2+h*B.card; linarith
    · have b : B=∅:=not_nonempty_iff_eq_empty.mp bn
      have empty : blocks 4 B=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro e he; obtain ⟨sub,sz,_⟩:=mem_blocks.mp he
        have small:=card_le_card sub; rw [sz,b,card_empty] at small; omega
      unfold mass; rw [empty,b]; simp

private theorem outside {S A F : Finset V} (cap : (blocks 5 S).card=0) (asub : A⊆S)
    (fs : F⊆A) (proper : F≠A) (fl : flat A F) {q h : ℝ} (qp : 0≤q)
    (eq : mass A=q*(A.card:ℝ)^2+h*A.card) (ub : mass F≤q*(F.card:ℝ)^2+h*F.card) :
    h≤(A.card:ℝ)-F.card := by
  have sz : F.card<A.card := card_lt_card (ssubset_of_subset_of_ne fs proper)
  have ar : (F.card:ℝ)<A.card := by exact_mod_cast sz
  have diff : ((A\F).card:ℝ)=(A.card:ℝ)-F.card := by
    rw [card_sdiff_of_subset fs,Nat.cast_sub (card_le_card fs)]
  have upper : mass A≤ mass F+((A\F).card:ℝ)^2 := by unfold mass; exact_mod_cast loss cap asub fs fl
  rw [diff,eq] at upper
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ar.le 2) qp
  apply le_of_mul_le_mul_right (a:=((A.card:ℝ)-F.card)) _ (sub_pos.mpr ar)
  nlinarith only [sq,ub,upper]

variable {Y : Type*} [DecidableEq Y]

def cell (A : Finset V) (f : V→Y) (y : Y) := A.filter (fun x => f x=y)

def crossing (A : Finset V) (f : V→Y) :=
  blocks 4 A\(A.image f).biUnion (fun y => blocks 4 (cell A f y))

theorem crossing_iff {A e : Finset V} {f : V→Y} :
    e∈crossing A f ↔ e∈blocks 4 A ∧ ∃x∈e,∃z∈e,f x≠f z := by
  constructor
  · rintro he; obtain ⟨ea,out⟩:=mem_sdiff.mp he; refine ⟨ea,?_⟩
    obtain ⟨es,sz,col⟩:=mem_blocks.mp ea
    obtain ⟨p,hp⟩:=card_pos.mp (show 0<e.card by omega)
    by_contra! same; apply out; refine mem_biUnion.mpr ⟨f p,mem_image_of_mem _ (es hp),mem_blocks.mpr ⟨?_,sz,col⟩⟩
    intro z hz; exact mem_filter.mpr ⟨es hz,same z hz p hp⟩
  · rintro ⟨ea,x,hx,z,hz,diff⟩; refine mem_sdiff.mpr ⟨ea,?_⟩
    intro h; obtain ⟨y,_,hy⟩:=mem_biUnion.mp h
    have sub:=(mem_blocks.mp hy).1
    exact diff ((mem_filter.mp (sub hx)).2.trans (mem_filter.mp (sub hz)).2.symm)

/-- A partition is suitable if no four-point line loses exactly one point
on restricting to one of its parts. -/
def admissible (A : Finset V) (f : V→Y) := ∀y,flat A (cell A f y)

theorem cross_many {S A : Finset V} (cap : (blocks 5 S).card=0) (asub : A⊆S)
    {q h : ℝ} (qp : 0≤q) (eq : mass A=q*(A.card:ℝ)^2+h*A.card)
    (best : ∀B⊆S,mass B≤q*(B.card:ℝ)^2+h*B.card)
    {f : V→Y} (adm : admissible A f) (varies : ∃x∈A,∃z∈A,f x≠f z) :
    q*h*A.card≤(crossing A f).card := by
  let C:=A.image f
  let F:=cell A f
  have sub (y : Y) : F y⊆A := filter_subset ..
  have proper (y : Y) : F y≠A := by
    intro all; obtain ⟨x,hx,z,hz,ne⟩:=varies
    rw [←all] at hx hz
    exact ne ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have bound (y : Y) : mass (F y)≤(q*(A.card-h)+h)*(F y).card := by
    have ub:=best (F y) ((sub y).trans asub)
    have out:=outside cap asub (sub y) (proper y) (adm y) qp eq ub
    have scale:=mul_le_mul_of_nonneg_right (show ((F y).card:ℝ)≤A.card-h by linarith) (Nat.cast_nonneg (F y).card : (0:ℝ)≤(F y).card)
    nlinarith only [ub,mul_le_mul_of_nonneg_left scale qp]
  have partition : (∑y∈C,((F y).card:ℝ))=A.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=A) (t:=C) (f:=f) (fun _ h => mem_image_of_mem _ h)).symm
  let M:=C.biUnion (fun y => blocks 4 (F y))
  have mt : M⊆blocks 4 A := by
    intro e he; obtain ⟨y,_,hy⟩:=mem_biUnion.mp he; exact blocks_mono (sub y) 4 hy
  have cnt : ((crossing A f).card:ℝ)+M.card=mass A := by unfold mass; change (((blocks 4 A\M).card:ℝ)+M.card)=_; exact_mod_cast card_sdiff_add_card_eq_card mt
  have total : (M.card:ℝ)≤(q*(A.card-h)+h)*A.card := calc
    _ ≤ ∑y∈C,mass (F y) := by unfold mass; exact_mod_cast (card_biUnion_le : M.card≤∑y∈C,(blocks 4 (F y)).card)
    _ ≤ ∑y∈C,(q*(A.card-h)+h)*(F y).card := sum_le_sum (fun y _ => bound y)
    _ = _ := by rw [←mul_sum,partition]
  nlinarith only [cnt,total,eq]

/-- Every positive-density configuration contains a linear-size core.
Every nonconstant suitable partition of that core cuts at least
δ³ n²/8 four-point lines. The choice of core is uniform in the partition. -/
theorem partition_core (S : Finset V) (cap : (blocks 5 S).card=0) (nonempty : S.Nonempty)
    (δ : ℝ) (pos : 0<δ) (dense : δ*(S.card:ℝ)^2≤ mass S) :
    ∃A⊆S, δ*S.card/2≤(A.card:ℝ) ∧ 4≤A.card ∧ ∀f : V→Y,admissible A f →
      (∃x∈A,∃z∈A,f x≠f z) → δ^3*(S.card:ℝ)^2/8≤(crossing A f).card := by
  obtain ⟨A,asub,q,high,an,eq,best⟩:=extremizer S nonempty δ pos dense
  have qp : 0≤q := (half_pos pos).le.trans high
  have ar : (0:ℝ)<A.card := Nat.cast_pos.mpr an.card_pos
  have hc : 0≤δ*S.card/2 := by positivity
  have sq : mass A≤(A.card:ℝ)^2 := by unfold mass; exact_mod_cast square_bound cap asub
  have low : δ*S.card/2≤(A.card:ℝ) := by
    apply le_of_mul_le_mul_right (a:=(A.card:ℝ)) _ ar
    nlinarith only [sq,eq,mul_nonneg qp (sq_nonneg (A.card:ℝ))]
  have mp : 0 < mass A := by
    rw [eq]; exact add_pos_of_nonneg_of_pos (mul_nonneg qp (sq_nonneg _))
      (mul_pos (div_pos (mul_pos pos (Nat.cast_pos.mpr nonempty.card_pos)) (by norm_num)) ar)
  obtain ⟨e,he⟩:=card_pos.mp (Nat.cast_pos.mp mp)
  have es:=(mem_blocks.mp he).2.1
  have four : 4≤A.card := es ▸ card_le_card (mem_blocks.mp he).1
  refine ⟨A,asub,low,four,?_⟩; intro f adm varies
  calc
    _ = (δ/2)*(δ*S.card/2)*(δ*S.card/2) := by ring
    _ ≤ q*(δ*S.card/2)*A.card := mul_le_mul (mul_le_mul_of_nonneg_right high hc) low hc (mul_nonneg qp hc)
    _ ≤ _ := cross_many cap asub qp eq best adm varies

end Erdos101PartitionCore

/- Coordinate cuts give bounded lists of affine division ratios. -/
noncomputable section
namespace Erdos101AlphabetCross
open Finset EuclideanGeometry Erdos101AlphabetPoints Erdos101AlphabetBlocks Erdos101PartitionCore
open scoped Classical

universe u
variable {I : Type u} [Fintype I]

omit [Fintype I] in
theorem coord_admissible (A : Finset (Space I)) (i : I) : admissible A (fun x => x i) := by
  intro y e he missing
  obtain ⟨ea,sz,col⟩:=mem_blocks.mp he
  let F:=cell A (fun x => x i) y
  have lo : (e∩F).card≤1 := by
    by_contra! many; obtain ⟨p,hp,q,hq,ne⟩:=one_lt_card.mp many
    obtain ⟨pe,pF⟩:=mem_inter.mp hp; obtain ⟨qe,qF⟩:=mem_inter.mp hq
    have eq : p i=q i := (mem_filter.mp pF).2.trans (mem_filter.mp qF).2.symm
    apply missing; intro x hx; refine mem_filter.mpr ⟨ea hx,?_⟩
    by_contra diff; have df : x i≠p i := fun e => diff (e.trans (mem_filter.mp pF).2)
    exact ne (Erdos101AlphabetPoints.coord_inj col hx pe df pe qe eq)
  have count:=card_sdiff_add_card_inter e F
  change 2≤(e\F).card; omega

def ratioList (A : Finset ℝ) : Finset ℝ :=
  (((A ×ˢ (A ×ˢ A)).image (fun p => (p.2.2-p.1)/(p.2.1-p.1))).erase 0).erase 1

theorem ratio_size (A : Finset ℝ) : (ratioList A).card≤A.card^3 := by
  apply (card_erase_le ..).trans; apply (card_erase_le ..).trans
  exact card_image_le.trans (by simp [pow_succ,Nat.mul_assoc])

private theorem third {V : Type*} (e : Finset V) (sz : e.card=4) (p q : V) : ∃r∈e,r≠p ∧ r≠q := by
  by_contra! no
  have sub : e⊆{p,q} := by
    intro r hr; by_cases rp : r=p
    · simp [rp]
    · simp [no r hr rp]
  have le:=card_le_card sub; have hi : ({p,q}:Finset V).card≤2 := (card_insert_le p {q}).trans (by simp)
  omega

omit [Fintype I] in
theorem witness {S A : Finset (Space I)} (asub : A⊆S) (i : I) {e : Finset (Space I)}
    (cut : e∈crossing A (fun x => x i)) : ∃p∈e,∃q∈e,p≠q ∧
      ∃t∈ratioList (S.image (fun x => x i)),(1-t) • p+t • q∈e := by
  obtain ⟨he,p,hp,q,hq,diff⟩:=crossing_iff.mp cut
  obtain ⟨ea,sz,col⟩:=mem_blocks.mp he
  have pq : p≠q:=fun h => diff (congrFun h i)
  obtain ⟨r,hr,rp,rq⟩:=third e sz p q
  obtain ⟨t,ht⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (col.mem_affineSpan_of_mem_of_ne hp hq hr pq)
  have val : (1-t) • p+t • q=r := by simpa [AffineMap.lineMap_apply_module] using ht
  have eq : (r i-p i)/(q i-p i)=t := by
    apply (div_eq_iff (sub_ne_zero.mpr diff.symm)).mpr
    have h:=congrFun val i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h; linear_combination -h
  have nz : t≠0 := by intro z; apply rp; simpa [z] using val.symm
  have no : t≠1 := by intro z; apply rq; simpa [z] using val.symm
  let F:=S.image (fun x => x i)
  have mem (x) (hx : x∈e) : x i∈F := mem_image_of_mem _ (asub (ea hx))
  refine ⟨p,hp,q,hq,pq,t,mem_erase.mpr ⟨no,mem_erase.mpr ⟨nz,?_⟩⟩,val ▸ hr⟩
  exact mem_image.mpr ⟨(p i,q i,r i),mem_product.mpr ⟨mem p hp,mem_product.mpr ⟨mem q hq,mem r hr⟩⟩,eq⟩

def pairs {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) (t : ℝ) :=
  (S ×ˢ S).filter (fun p => (1-t) • p.1+t • p.2∈S)

theorem mem_pairs {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Finset V} {t : ℝ} {p : V×V} :
    p∈pairs S t ↔ p.1∈S ∧ p.2∈S ∧ (1-t) • p.1+t • p.2∈S := by simp [pairs,and_assoc]

omit [Fintype I] in
theorem crossing_bound {S A : Finset (Space I)} (cap : (blocks 5 S).card=0) (asub : A⊆S) (i : I) :
    (crossing A (fun x => x i)).card≤∑t∈ratioList (S.image (fun x => x i)),(pairs S t).card := by
  let E:=crossing A (fun x => x i)
  let R:=ratioList (S.image (fun x => x i))
  choose p hp q hq diff t ht hit using (fun e : E => witness asub i e.property)
  let tag (e : E) := (p e,q e)
  have es (e : E) : e.val∈blocks 4 S := blocks_mono asub 4 (crossing_iff.mp e.property).1
  have sub (e : E) : e.val⊆S := (mem_blocks.mp (es e)).1
  have inj : Function.Injective tag := by
    intro e f h; apply Subtype.ext
    have pp : p e=p f :=congrArg Prod.fst h; have qq : q e=q f:=congrArg Prod.snd h
    exact block_unique cap (es e) (es f) (hp e) (hq e) (pp ▸ hp f) (qq ▸ hq f) (diff e)
  have all : univ.image tag⊆R.biUnion (pairs S) := by
    intro w hw; obtain ⟨e,_,rfl⟩:=mem_image.mp hw
    exact mem_biUnion.mpr ⟨t e,ht e,mem_filter.mpr ⟨mem_product.mpr ⟨sub e (hp e),sub e (hq e)⟩,sub e (hit e)⟩⟩
  exact (show E.card≤(R.biUnion (pairs S)).card by simpa [card_image_of_injective _ inj] using card_le_card all).trans card_biUnion_le

end Erdos101AlphabetCross

/- Power growth of sumsets in arbitrary finite products of bounded real alphabets. -/
noncomputable section
namespace Erdos101AlphabetGrowth
open Finset
open scoped Classical Pointwise

def bad (A : Finset ℝ) := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image
  (fun e => (e.1.1-e.1.2)/(e.2.1-e.2.2))

theorem bad_size (A : Finset ℝ) : (bad A).card≤A.card^4 :=
  card_image_le.trans (by simp [pow_succ,Nat.mul_assoc])

private theorem decode (A : Finset ℝ) {t : ℝ} (good : t∉bad A) {x y u v : ℝ}
    (hx : x∈A) (hy : y∈A) (hu : u∈A) (hv : v∈A) (eq : x+t*y=u+t*v) : x=u ∧ y=v := by
  by_cases same : y=v
  · exact ⟨by linarith only [same ▸ eq],same⟩
  · exfalso; apply good
    refine mem_image.mpr ⟨((u,x),(y,v)),mem_product.mpr ⟨mem_product.mpr ⟨hu,hx⟩,mem_product.mpr ⟨hy,hv⟩⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr same)).mpr; linarith only [eq]

private theorem good_choice (K : ℕ) (A : Finset ℝ) (size : A.card≤K) :
    ∃j : Fin (K^4+1), (j.val+1:ℝ)∉bad A := by
  by_contra! all
  let val (j : Fin (K^4+1)) : ℝ := j.val+1
  have inj : Function.Injective val := by intro x y h; apply Fin.ext; exact_mod_cast (add_right_cancel h : (x.val:ℝ)=y.val)
  have sub : univ.image val⊆bad A := by intro x hx; obtain ⟨j,_,rfl⟩:=mem_image.mp hx; exact all j
  have lo : K^4+1≤(bad A).card := by simpa [card_image_of_injective _ inj] using card_le_card sub
  have hi := (bad_size A).trans (Nat.pow_le_pow_left size 4)
  omega

private theorem repeated {V : Type*} [AddCommGroup V] [DecidableEq V] {S : Finset V} {x : V} (hx : x∈S) (m : ℕ) :
    m • x∈m • S := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,succ_nsmul]; exact mem_add.mpr ⟨_,ih,_,hx,rfl⟩

/-- Write L = K^4+1. For some integer m between 1 and L, the (m+1)-fold
sumset of any n-point subset of a K-letter product has Lth power at
least n^(L+1). The dimension and real alphabets are arbitrary. -/
theorem dilate (I : Type*) [Fintype I] (S : Finset (I→ℝ)) (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K) :
    ∃m : ℕ,1 ≤ m ∧ m≤K^4+1 ∧
      S.card^(K^4+1+1)≤((m+1) • S).card^(K^4+1) := by
  let L:=K^4+1
  let A (i : I):=S.image (fun x => x i)
  choose group good using (fun i => good_choice K (A i) (alphabet i))
  let J (j : Fin L):={ i : I // group i=j }
  let pr (j : Fin L) (x : I→ℝ) (i : J j) := x i.val
  let T (j : Fin L):=S.image (pr j)
  let vect (x : S) (j : Fin L) : T j := ⟨pr j x.val,mem_image_of_mem _ x.property⟩
  have vi : Function.Injective vect := by
    intro x y h; apply Subtype.ext; funext i
    exact congrFun (congrArg Subtype.val (congrFun h (group i))) (⟨i,rfl⟩ : J (group i))
  have prod : S.card≤∏j,(T j).card := by
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective vect vi
  have hn : (univ : Finset (Fin L)).Nonempty := ⟨⟨0,by dsimp [L]; omega⟩,mem_univ _⟩
  obtain ⟨j,_,maximal⟩:=univ.exists_max_image (fun j : Fin L => (T j).card) hn
  have wide : S.card≤(T j).card^L := prod.trans (calc
    _ ≤ ∏_r : Fin L,(T j).card := prod_le_prod' (fun r hr => maximal r hr)
    _ = _ := by simp)
  choose rep inside tagged using (fun y : T j => mem_image.mp y.property)
  let m:=j.val+1
  let tag (w : S×(T j)) := w.1.val+m • rep w.2
  have inject : Function.Injective tag := by
    intro u v eq
    have point (i : J j) : u.1.val i.val=v.1.val i.val ∧ rep u.2 i.val=rep v.2 i.val := by
      have e:=congrFun eq i.val
      change (u.1.val+m • rep u.2) i.val=(v.1.val+m • rep v.2) i.val at e
      simp only [Pi.add_apply,nsmul_eq_mul,m,Nat.cast_add,Nat.cast_one] at e
      apply decode (A i.val) (t:=j.val+1) _ (mem_image_of_mem _ u.1.property)
        (mem_image_of_mem _ (inside u.2)) (mem_image_of_mem _ v.1.property) (mem_image_of_mem _ (inside v.2)) e
      simpa only [i.property] using good i.val
    have second : u.2=v.2 := by
      apply Subtype.ext; rw [←tagged u.2,←tagged v.2]; funext i; exact (point i).2
    apply Prod.ext _ second; apply Subtype.ext
    change u.1.val+m • rep u.2=v.1.val+m • rep v.2 at eq
    rw [second] at eq; exact add_right_cancel eq
  have target : univ.image tag⊆(m+1) • S := by
    intro z hz; obtain ⟨w,_,rfl⟩:=mem_image.mp hz; rw [succ_nsmul]
    exact mem_add.mpr ⟨_,repeated (inside w.2) m,_,w.1.property,add_comm ..⟩
  have bound : S.card*(T j).card≤((m+1) • S).card := by
    simpa [card_image_of_injective _ inject] using card_le_card target
  refine ⟨m,by dsimp [m]; omega,by dsimp [m]; exact j.isLt,?_⟩
  change S.card^(L+1)≤((m+1) • S).card^L
  calc _ = S.card^L*S.card := pow_succ ..
       _ ≤ S.card^L*(T j).card^L := Nat.mul_le_mul_left _ wide
       _ = (S.card*(T j).card)^L := (mul_pow ..).symm
       _ ≤ _ := Nat.pow_le_pow_left bound L

/-- Small difference doubling bounds the size by a power of the doubling
constant depending only on the coordinate alphabet size. -/
theorem size_of_doubling (I : Type*) [Fintype I] (S : Finset (I→ℝ)) (K : ℕ)
    (alphabet : ∀i,(S.image (fun x => x i)).card≤K) (nonempty : S.Nonempty)
    (D : ℝ) (one : 1≤D) (small : ((S-S).card:ℝ)≤D*S.card) :
    (S.card:ℝ)≤D^((K^4+1+1)*(K^4+1)) := by
  let L:=K^4+1
  obtain ⟨m,_,ml,dense⟩:=dilate I S K alphabet
  have sn : (0:ℝ)<S.card := Nat.cast_pos.mpr nonempty.card_pos
  have ratio : ((S-S).card:ℝ)/S.card≤D := (div_le_iff₀ sn).mpr small
  have pl:=pluennecke_ruzsa_inequality_nsmul_sub nonempty S (m+1)
  have cast : (((m+1) • S).card:ℝ)≤(((S-S).card:ℝ)/S.card)^(m+1)*S.card := by simpa using (NNRat.cast_le (K:=ℝ)).mpr pl
  have step : (((m+1) • S).card:ℝ)≤D^(L+1)*S.card := calc
    _ ≤ _ := cast
    _ ≤ D^(m+1)*S.card := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio _) sn.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (Nat.succ_le_succ ml)) sn.le
  have power : (S.card:ℝ)^(L+1)≤(D^(L+1)*S.card)^L :=
    (show (S.card:ℝ)^(L+1)≤(((m+1) • S).card:ℝ)^L by exact_mod_cast dense).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) step L)
  rw [pow_succ,mul_pow,←pow_mul,mul_comm ((S.card:ℝ)^L)] at power
  exact le_of_mul_le_mul_right power (pow_pos sn L)

end Erdos101AlphabetGrowth

/- Quantitative restricted sums for bounded real coordinate alphabets. -/
noncomputable section
namespace Erdos101AlphabetBSG
open Finset Erdos101AlphabetGrowth Erdos101AlphabetPath
open scoped Classical Pointwise

/-- Quantitative graph BSG with |C| ≤ n. The proof sums lengths of
three-edge paths over the individual fibers of the alternating triple sum. -/
theorem rectangle {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) (nonempty : A.Nonempty) (size : A.card=B.card) (cs : C.card≤A.card)
    (η : ℝ) (pos : 0<η) (one : η≤1) (E : Finset (G×G)) (edges : E⊆A ×ˢ B)
    (dense : η*(A.card:ℝ)^2≤E.card) (hits : ∀p∈E,p.1+p.2∈C) :
    ∃U⊆A,∃W⊆B,(η/8)*A.card≤(U.card:ℝ) ∧ (η/8)*A.card≤(W.card:ℝ) ∧
      ((U+W).card:ℝ)≤(4096/η^5)*A.card := by
  have n : (0:ℝ)<A.card := Nat.cast_pos.mpr nonempty.card_pos
  obtain ⟨U,W,ua,wb,us,ws,paths⟩:=dense_bipartite_has_path3_rectangle η pos one A B nonempty size E edges
    (by rw [←size]; nlinarith only [dense])
  let T:=C ×ˢ (C ×ˢ C)
  let tag (p : G×G×G) := p.1-p.2.1+p.2.2
  let F (s : G) := T.filter (fun p => tag p=s)
  have many (s) (hs : s∈U+W) : η^5/4096*(A.card:ℝ)^2≤(F s).card := by
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hs
    have bridge:=path3_count_le_triple_rep_count A B C E hits a b
    change _≤(F (a+b)).card at bridge
    simpa only [show (2:ℝ)^12=4096 by norm_num] using (paths a ha b hb).trans (Nat.cast_le.mpr bridge)
  have count : (∑s∈U+W,(F s).card)≤C.card^3 := by
    dsimp only [F]; rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans (by simp [T,pow_succ,Nat.mul_assoc])
  have tot : ((U+W).card:ℝ)*(η^5/4096*(A.card:ℝ)^2)≤(A.card:ℝ)^3 := calc
    _ = ∑_s∈U+W,η^5/4096*(A.card:ℝ)^2 := by simp
    _ ≤ ∑s∈U+W,((F s).card:ℝ) := sum_le_sum many
    _ ≤ (C.card:ℝ)^3 := by exact_mod_cast count
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_left cs 3
  refine ⟨U,ua,W,wb,us,ws,?_⟩
  apply le_of_mul_le_mul_right (a:=η^5/4096*(A.card:ℝ)^2) _ (by positivity)
  calc _ ≤ (A.card:ℝ)^3 := tot
       _ = _ := by field_simp

/-- A fixed density η of restricted pairs forces a size polynomial in
1/η for every fixed alphabet size. -/
theorem restricted_bound (I : Type*) [Fintype I] (S B C : Finset (I→ℝ))
    (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K) (nonempty : S.Nonempty)
    (size : S.card=B.card) (cs : C.card≤S.card) (η : ℝ) (pos : 0<η) (one : η≤1)
    (E : Finset ((I→ℝ)×(I→ℝ))) (edges : E⊆S ×ˢ B) (dense : η*(S.card:ℝ)^2≤E.card)
    (hits : ∀p∈E,p.1+p.2∈C) :
    (η/8)*S.card≤((32768/η^6)^2)^((K^4+1+1)*(K^4+1)) := by
  obtain ⟨U,us,W,_,su,sw,sum⟩:=rectangle S B C nonempty size cs η pos one E edges dense hits
  let c:=η/8
  let D:=4096/η^5
  have cp : 0<c := by dsimp [c]; positivity
  have dp : 0≤D := by dsimp [D]; positivity
  have np : (0:ℝ)<S.card:=Nat.cast_pos.mpr nonempty.card_pos
  have up : (0:ℝ)<U.card := (mul_pos cp np).trans_le su
  have alp (i : I) : (U.image (fun x => x i)).card≤K := (card_le_card (image_subset_image us)).trans (alphabet i)
  have tri : ((U-U).card:ℝ)*W.card≤((U+W).card:ℝ)^2 := by
    simpa only [pow_two] using (show ((U-U).card:ℝ)*W.card≤((U+W).card:ℝ)*(U+W).card by
      exact_mod_cast ruzsa_triangle_inequality_sub_add_add U W U)
  have diff : ((U-U).card:ℝ)*(c*S.card)≤(D*S.card)^2 :=
    (mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg _)).trans (tri.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) sum 2))
  have small : ((U-U).card:ℝ)≤(D/c)^2*U.card := by
    have ratio : ((U-U).card:ℝ)≤D^2/c*S.card := by
      apply le_of_mul_le_mul_right (a:=c*S.card) _ (mul_pos cp np)
      calc _ ≤ _ := diff
           _ = _ := by field_simp
    calc _ ≤ _ := ratio
         _ = (D/c)^2*(c*S.card) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left su (sq_nonneg _)
  have one' : 1≤(D/c)^2 := by
    have hp:=pow_le_pow_left₀ pos.le one 5; norm_num at hp
    have d1 : 1≤D := by dsimp [D]; apply (le_div_iff₀ (pow_pos pos _)).mpr; linarith only [hp]
    have c1 : c≤1 := by dsimp [c]; linarith only [one]
    have o : 1≤D/c := (one_le_div cp).mpr (c1.trans d1)
    nlinarith only [o,sq_nonneg (D/c-1)]
  have result:=su.trans (size_of_doubling I U K alp (card_pos.mp (Nat.cast_pos.mp up)) _ one' small)
  have equiv : D/c=32768/η^6 := by dsimp [D,c]; field_simp; ring
  rwa [equiv] at result

end Erdos101AlphabetBSG

/- A uniform power saving for every bounded alphabet. -/
noncomputable section
namespace Erdos101AlphabetPower
open Finset EuclideanGeometry Erdos101AlphabetPoints Erdos101AlphabetBlocks Erdos101PartitionCore Erdos101AlphabetCross Erdos101AlphabetBSG
open scoped Classical Pointwise

def growthPower (K : ℕ) := (K^4+1+1)*(K^4+1)
def ratioPower (K : ℕ) := 6*(2*growthPower K)+1
def exponent (K : ℕ) := 3*ratioPower K
def coordinateFactor (K : ℕ) := 8*(K^3+1)
def constant (K : ℕ) := (8*32768^(2*growthPower K))*(coordinateFactor K)^ratioPower K

variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem density_ratio (S : Finset (Space I)) (cap : (blocks 5 S).card=0) (ne : S.Nonempty)
    (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K) {δ : ℝ} (pos : 0<δ)
    (dense : δ*(S.card:ℝ)^2≤ mass S) :
    ∃t : ℝ,t≠0 ∧ t≠1 ∧ (δ^3/coordinateFactor K)*(S.card:ℝ)^2≤(pairs S t).card := by
  obtain ⟨A,asub,_,four,core⟩:=partition_core (Y:=ℝ) S cap ne δ pos dense
  obtain ⟨x,hx,y,hy,dif⟩:=one_lt_card.mp (show 1<A.card by omega)
  obtain ⟨i,di⟩:=Function.ne_iff.mp dif
  let f (x : Space I):=x i
  have many:=core f (coord_admissible A i) ⟨x,hx,y,hy,di⟩
  let R:=ratioList (S.image f)
  let η:=δ^3/(coordinateFactor K:ℝ)
  have den : 0<(coordinateFactor K:ℝ) := by dsimp [coordinateFactor]; positivity
  have ep : 0<η := div_pos (pow_pos pos _) den
  have nr : (0:ℝ)<S.card := Nat.cast_pos.mpr ne.card_pos
  have reach : ∃t∈R,η*(S.card:ℝ)^2≤(pairs S t).card := by
    by_contra! small
    have c:=crossing_bound cap asub i
    have rc : R.card≤K^3 := (ratio_size _).trans (Nat.pow_le_pow_left (alphabet i) 3)
    have h : ((crossing A f).card:ℝ)≤(K:ℝ)^3*(η*(S.card:ℝ)^2) := calc
      _ ≤ ∑t∈R,((pairs S t).card:ℝ) := by exact_mod_cast c
      _ ≤ ∑_t∈R,η*(S.card:ℝ)^2 := sum_le_sum (fun t ht => (small t ht).le)
      _ = (R.card:ℝ)*(η*(S.card:ℝ)^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast rc) (by positivity)
    have id : ((K:ℝ)^3+1)*(η*(S.card:ℝ)^2)=δ^3*(S.card:ℝ)^2/8 := by
      dsimp [η,coordinateFactor]; push_cast; field_simp
    nlinarith only [h,many,id,mul_pos ep (sq_pos_of_pos nr)]
  obtain ⟨t,ht,ok⟩:=reach; exact ⟨t,(mem_erase.mp (mem_erase.mp ht).2).1,(mem_erase.mp ht).1,ok⟩

private theorem fixed_ratio (S : Finset (Space I)) (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K)
    (ne : S.Nonempty) {t η : ℝ} (nz : t≠0) (no : t≠1) (ep : 0<η) (one : η≤1)
    (rich : η*(S.card:ℝ)^2≤(pairs S t).card) :
    (η/8)*S.card≤((32768/η^6)^2)^growthPower K := by
  have hu : 1-t≠0 := sub_ne_zero.mpr no.symm
  let q:=(1-t)⁻¹*t
  have nonzero : q≠0 := mul_ne_zero (inv_ne_zero hu) nz
  let B:=S.image (fun z => q • z)
  let C:=S.image (fun z => (1-t)⁻¹ • z)
  let E:=(S ×ˢ B).filter (fun p => p.1+p.2∈C)
  have bs : S.card=B.card := (card_image_of_injective _ (smul_right_injective (Space I) nonzero)).symm
  have cnt : (pairs S t).card≤E.card := by
    apply card_le_card_of_injOn (fun p => (p.1,q • p.2))
    · intro p hp; obtain ⟨hx,hy,hm⟩:=mem_pairs.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image_of_mem _ hy⟩,mem_image.mpr ⟨_,hm,?_⟩⟩
      simp [smul_add,smul_smul,q,hu]
    · intro p _ s _ h; obtain ⟨eq,eq'⟩:=Prod.mk.inj h
      exact Prod.ext eq (smul_right_injective (Space I) nonzero eq')
  exact restricted_bound I S B C K alphabet ne bs card_image_le η ep one E (filter_subset ..)
    (rich.trans (Nat.cast_le.mpr cnt)) (fun _ he => (mem_filter.mp he).2)

private theorem polynomial {K : ℕ} {δ n : ℝ} (dp : 0<δ) :
    let η:=δ^3/(coordinateFactor K:ℝ)
    (η/8)*n≤((32768/η^6)^2)^growthPower K → n*δ^exponent K≤constant K := by
  intro η h
  let G:=growthPower K
  let A:ℝ:=coordinateFactor K
  have ap : 0<A := by dsimp [A,coordinateFactor]; positivity
  have hp : 0<η := div_pos (pow_pos dp _) ap
  change (η/8)*n≤((32768/η^6)^2)^G at h
  rw [←pow_mul,div_pow,←pow_mul] at h
  have h1 := (le_div_iff₀ (pow_pos hp _)).mp h
  have h2 : n*η^ratioPower K≤8*(32768:ℝ)^(2*G) := by
    change n*η^(6*(2*G)+1)≤_
    rw [pow_succ]; nlinarith only [h1]
  change n*(δ^3/A)^ratioPower K≤_ at h2
  rw [div_pow,←pow_mul,←mul_div_assoc] at h2
  have h3:=(div_le_iff₀ (pow_pos ap _)).mp h2
  simpa only [constant,exponent,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,G,A] using h3

/-- A density δ of four-point lines forces a size polynomial in 1/δ,
with constants depending only on K. -/
theorem density_bound (S : Finset (Space I)) (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K)
    (cap : (blocks 5 S).card=0) (ne : S.Nonempty) {δ : ℝ} (dp : 0<δ)
    (dense : δ*(S.card:ℝ)^2≤ mass S) : (S.card:ℝ)*δ^exponent K≤constant K := by
  have nr : (0:ℝ)<S.card:=Nat.cast_pos.mpr ne.card_pos
  have h : mass S≤(S.card:ℝ)^2 := by unfold mass; exact_mod_cast square_bound cap (Subset.refl S)
  have one : δ≤1 := le_of_mul_le_mul_right ((dense.trans h).trans_eq (one_mul _).symm) (sq_pos_of_pos nr)
  obtain ⟨t,nz,no,rich⟩:=density_ratio S cap ne K alphabet dp dense
  let η:=δ^3/(coordinateFactor K:ℝ)
  have ap : (1:ℝ)≤coordinateFactor K := by exact_mod_cast (show 1≤coordinateFactor K by dsimp [coordinateFactor]; omega)
  have ep : 0<η := div_pos (pow_pos dp _) (zero_lt_one.trans_le ap)
  have dpow : δ^3≤1 := by simpa only [one_pow] using pow_le_pow_left₀ dp.le one 3
  have eo : η≤1 := (div_le_one (zero_lt_one.trans_le ap)).mpr (dpow.trans ap)
  exact polynomial (K:=K) dp (fixed_ratio S K alphabet ne nz no ep eo rich)

/-- With m four-point lines and n points, m^E ≤ C_K n^(2E-1).
Here E = 3(12(K^4+2)(K^4+1)+1), so this saves a fixed positive
power of n for every fixed K, uniformly in dimension and spacing. -/
theorem power_bound (S : Finset (Space I)) (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K)
    (cap : (blocks 5 S).card=0) :
    (blocks 4 S).card^exponent K≤constant K*S.card^(2*exponent K-1) := by
  let E:=exponent K
  have epos : 0<E := by dsimp [E,exponent,ratioPower]; positivity
  by_cases zero : (blocks 4 S).card=0
  · simp [zero,show exponent K≠0 from epos.ne']
  have mp : (0:ℝ)<(blocks 4 S).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have upper : ((blocks 4 S).card:ℝ)≤(S.card:ℝ)^2 := by exact_mod_cast square_bound cap (Subset.refl S)
  have nr : (0:ℝ)<S.card := by
    by_contra! small; have e := le_antisymm small (Nat.cast_nonneg _); rw [e] at upper; nlinarith
  let δ:=((blocks 4 S).card:ℝ)/(S.card:ℝ)^2
  have dp : 0<δ:=div_pos mp (sq_pos_of_pos nr)
  have dense : δ*(S.card:ℝ)^2=mass S := div_mul_cancel₀ _ (sq_pos_of_pos nr).ne'
  have h:=density_bound S K alphabet cap (card_pos.mp (Nat.cast_pos.mp nr)) dp dense.le
  change (S.card:ℝ)*(((blocks 4 S).card:ℝ)/(S.card:ℝ)^2)^E≤constant K at h
  rw [div_pow,←pow_mul,←mul_div_assoc] at h
  have hc:=(div_le_iff₀ (pow_pos nr _)).mp h
  have succ : 2*E=(2*E-1)+1 := by omega
  rw [succ,pow_succ] at hc
  have result : ((blocks 4 S).card:ℝ)^E≤constant K*(S.card:ℝ)^(2*E-1) := by
    apply le_of_mul_le_mul_right (a:=(S.card:ℝ)) _ nr
    linarith only [hc]
  exact_mod_cast result

/-- The power saving in real-exponent notation. -/
theorem real_power_bound (S : Finset (Space I)) (K : ℕ) (alphabet : ∀i,(S.image (fun x => x i)).card≤K)
    (cap : (blocks 5 S).card=0) :
    ((blocks 4 S).card:ℝ)≤(constant K:ℝ)^(1/(exponent K:ℝ))*(S.card:ℝ)^(2-1/(exponent K:ℝ)) := by
  let E:=exponent K
  have ep : 0<E := by dsimp [E,exponent,ratioPower]; positivity
  have er : (0:ℝ)<E := Nat.cast_pos.mpr ep
  have inv : 0≤1/(E:ℝ) := by positivity
  have h : ((blocks 4 S).card:ℝ)^E≤(constant K:ℝ)*(S.card:ℝ)^(2*E-1) := by exact_mod_cast power_bound S K alphabet cap
  have lifted:=Real.rpow_le_rpow (by positivity) h inv
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at lifted
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _),mul_one_div,div_self er.ne',Real.rpow_one] at lifted
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)] at lifted
  have e : ((2*E-1:ℕ):ℝ)*(1/(E:ℝ))=2-1/(E:ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  rwa [e] at lifted

/-- The corresponding bound for the official number of real planar
four-point lines, under any finite incidence-preserving map. -/
theorem planar_power_bound (S : Finset (Space I)) (K : ℕ) (g : Space I→EuclideanSpace ℝ (Fin 2))
    (alphabet : ∀i,(S.image (fun x => x i)).card≤K) (ok : preserves S g)
    (cap : NonCollinearFor 5 ((S.image g) : Set (EuclideanSpace ℝ (Fin 2)))) :
    ((linesWithPointsFor 4 ((S.image g) : Set (EuclideanSpace ℝ (Fin 2)))).ncard:ℝ)≤
      (constant K:ℝ)^(1/(exponent K:ℝ))*(S.card:ℝ)^(2-1/(exponent K:ℝ)) := by
  have no : (blocks 5 S).card=0 := (map_count_inst (k:=5) ok (by decide)).symm.trans ((empty_five _).mpr cap)
  rw [←actual_four _ cap,map_count_inst (k:=4) ok (by decide)]
  exact real_power_bound S K alphabet no

end Erdos101AlphabetPower

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
