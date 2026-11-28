import Mathlib
import FormalConjectures.ErdosProblems.«101»

-- Credit: @ubuwaits

/-!
# Real projective triangles and Erdős problem 101

`Erdos101TriangleCore.gap_iff` proves an exact equivalence. It suffices to find one point
incident to fewer than `ε n` four-point lines in a sufficiently large finite set with three
specified corners and all remaining points strictly inside their fixed triangle. The usual
no-five-collinear condition is retained.

`Erdos101TriangleCore.triangle_core` constructs the triangular witness. From `n` points
with at least `δ n²` four-point lines it retains at least `δ n/4` points, at least
`δ n²/4` four-point lines, and degree at least `δ n/4` at every retained point.
`Erdos101SideReduction.dense_triangles` also gives a positive proportion of all unordered
vertex triples with three four-point sides. For each such triple a nonsingular projective
map sends the corners to the standard triangle and all but any prescribed fraction of the
original points to its strict interior. The map is finite on every original point.

`Erdos101Horizon.four_directions` gives a second normalization, deleting exactly four
collinear points. Four distinct slopes then support at most three points per line. For
each pair of slopes, linearly many points lie on triple lines of both slopes. The six
overlaps can have different point sets. At most `4n` of the original four-point lines
are lost. `Erdos101Horizon.gap_iff` proves equivalence to the stated directional case.

The proof groups lines by signs on a bounded random sample, uses the real chamber count
to bound the number of groups and applies graph triangle removal to a dense group. The
chamber computation includes Melchior's classical inequality (E. Melchior, Über Vielseite
der projektiven Ebene, Deutsche Mathematik 5 (1941), 461–475).
-/

/- Strict sign regions of real linear forms. Inserting one form counts the
regions it cuts on its kernel. The same restrictions count the chamber facets. -/

noncomputable section
namespace Erdos101Chambers

open Finset Filter
open scoped Classical Topology

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

abbrev Forms (ι V : Type*) [AddCommGroup V] [Module ℝ V] := ι → V →ₗ[ℝ] ℝ

def oriented (A : Forms ι V) (T : Finset ι) (i : ι) : V →ₗ[ℝ] ℝ :=
  if i ∈ T then A i else -A i

def strict (A : Forms ι V) (S T : Finset ι) (w : V) : Prop :=
  ∀ i∈S, 0 < oriented A T i w

def regions (A : Forms ι V) (S : Finset ι) (K : Submodule ℝ V) : Finset (Finset ι) :=
  S.powerset.filter (fun T => ∃ w∈K, strict A S T w)

@[simp] theorem mem_regions {A : Forms ι V} {S T : Finset ι} {K : Submodule ℝ V} :
    T ∈ regions A S K ↔ T ⊆ S ∧ ∃ w∈K, strict A S T w := by
  simp [regions]

@[simp] theorem regions_empty (A : Forms ι V) (K : Submodule ℝ V) :
    regions A ∅ K = {∅} := by
  ext T
  simp [Finset.subset_empty,strict,Finset.mem_singleton]
  exact fun _ => ⟨0,K.zero_mem⟩

theorem perturb (A : Forms ι V) {S T : Finset ι} {w : V} (h : strict A S T w) (z : V) :
    ∃ t : ℝ, 0<t ∧ strict A S T (w+t • z) := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i∈S, 0 < oriented A T i w+t*oriented A T i z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have cont : Continuous (fun t : ℝ => oriented A T i w+t*oriented A T i z) := by fun_prop
    apply cont.continuousAt (eventually_gt_nhds _)
    simpa using h i hi
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (pos.and (near.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,fun i hi => by simpa using hs i hi⟩

def positive (A : Forms ι V) (S : Finset ι) (K : Submodule ℝ V) (j : ι) :=
  S.powerset.filter (fun T => ∃ w∈K, strict A S T w ∧ 0 < A j w)

def negative (A : Forms ι V) (S : Finset ι) (K : Submodule ℝ V) (j : ι) :=
  S.powerset.filter (fun T => ∃ w∈K, strict A S T w ∧ A j w < 0)

@[simp] theorem mem_pos {A : Forms ι V} {S T : Finset ι} {K : Submodule ℝ V} {j : ι} :
    T ∈ positive A S K j ↔ T ⊆ S ∧ ∃ w∈K, strict A S T w ∧ 0 < A j w := by simp [positive]
@[simp] theorem mem_neg {A : Forms ι V} {S T : Finset ι} {K : Submodule ℝ V} {j : ι} :
    T ∈ negative A S K j ↔ T ⊆ S ∧ ∃ w∈K, strict A S T w ∧ A j w < 0 := by simp [negative]

theorem slice_sides {A : Forms ι V} {S T : Finset ι} {K : Submodule ℝ V} {j : ι}
    (nonzero : ∃ z∈K, 0<A j z)
    (h : T ∈ regions A S (K ⊓ (A j).ker)) :
    T ∈ positive A S K j ∧ T ∈ negative A S K j := by
  obtain ⟨sub,w,⟨wk,wz⟩,hw⟩ := mem_regions.mp h
  change A j w=0 at wz
  obtain ⟨z,zk,az⟩ := nonzero
  obtain ⟨t,ht,hp⟩ := perturb A hw z
  obtain ⟨s,hs,hn⟩ := perturb A hw (-z)
  refine ⟨mem_pos.mpr ⟨sub,_,K.add_mem wk (K.smul_mem t zk),hp,?_⟩,
    mem_neg.mpr ⟨sub,_,K.add_mem wk (K.smul_mem s (K.neg_mem zk)),hn,?_⟩⟩
  · simpa [wz] using mul_pos ht az
  · simpa [wz] using mul_neg_of_pos_of_neg hs (neg_neg_of_pos az)

theorem sides_slice {A : Forms ι V} {S T : Finset ι} {K : Submodule ℝ V} {j : ι}
    (hp : T ∈ positive A S K j) (hn : T ∈ negative A S K j) :
    T ∈ regions A S (K ⊓ (A j).ker) := by
  obtain ⟨sub,x,xk,sx,px⟩ := mem_pos.mp hp
  obtain ⟨_,y,yk,sy,ny⟩ := mem_neg.mp hn
  let w := (A j x) • y + (-(A j y)) • x
  refine mem_regions.mpr ⟨sub,w,⟨K.add_mem (K.smul_mem _ yk) (K.smul_mem _ xk),?_⟩,?_⟩
  · change A j w=0
    simp [w]; ring
  · intro i hi
    simpa [w] using add_pos (mul_pos px (sy i hi)) (mul_pos (neg_pos.mpr ny) (sx i hi))

theorem sides_union {A : Forms ι V} {S : Finset ι} {K : Submodule ℝ V} {j : ι}
    (nonzero : ∃ z∈K, 0<A j z) :
    positive A S K j ∪ negative A S K j = regions A S K := by
  ext T
  rw [Finset.mem_union]
  constructor
  · rintro (hp|hn)
    · obtain ⟨sub,w,wk,ww,_⟩ := mem_pos.mp hp
      exact mem_regions.mpr ⟨sub,w,wk,ww⟩
    · obtain ⟨sub,w,wk,ww,_⟩ := mem_neg.mp hn
      exact mem_regions.mpr ⟨sub,w,wk,ww⟩
  · intro h
    obtain ⟨sub,w,wk,ww⟩ := mem_regions.mp h
    rcases lt_trichotomy (A j w) 0 with h|h|h
    · exact Or.inr (mem_neg.mpr ⟨sub,w,wk,ww,h⟩)
    · exact Or.inl (slice_sides nonzero (mem_regions.mpr ⟨sub,w,⟨wk,h⟩,ww⟩)).1
    · exact Or.inl (mem_pos.mpr ⟨sub,w,wk,ww,h⟩)

theorem strict_insert {A : Forms ι V} {S T : Finset ι} {j : ι} (fresh : j∉S) (sub : T⊆S) (w : V) :
    (strict A (insert j S) (insert j T) w ↔ strict A S T w ∧ 0<A j w) ∧
    (strict A (insert j S) T w ↔ strict A S T w ∧ A j w<0) := by
  have agree (i) (hi : i∈S) : oriented A (insert j T) i = oriented A T i := by
    have ne : i≠j := fun h => fresh (h ▸ hi)
    simp [oriented,ne]
  have jt : j∉T := fun h => fresh (sub h)
  unfold strict
  simp only [Finset.forall_mem_insert]
  have pj : oriented A (insert j T) j = A j := by simp [oriented]
  have nj : oriented A T j = -A j := by simp [oriented,jt]
  simp only [pj,nj,LinearMap.neg_apply,neg_pos]
  constructor
  · constructor
    · exact fun ⟨h,k⟩ => ⟨fun i hi => by simpa only [← agree i hi] using k i hi,h⟩
    · exact fun ⟨k,h⟩ => ⟨h,fun i hi => by simpa only [agree i hi] using k i hi⟩
  · exact and_comm

def halves (P N : Finset (Finset ι)) (j : ι) := P.image (insert j) ∪ N

theorem in_halves {P N : Finset (Finset ι)} {j : ι} {T : Finset ι} :
    T∈halves P N j ↔ (∃ U∈P, insert j U=T) ∨ T∈N := by simp [halves]

theorem regions_halves {A : Forms ι V} {S : Finset ι} {K : Submodule ℝ V} {j : ι}
    (fresh : j∉S) :
    regions A (insert j S) K = halves (positive A S K j) (negative A S K j) j := by
  ext T
  rw [in_halves]
  constructor
  · intro h
    obtain ⟨sub,w,wk,ww⟩ := mem_regions.mp h
    by_cases inT : j∈T
    · let U := T.erase j
      have us : U⊆S := by
        intro i hi
        exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hi).2)).resolve_left (Finset.mem_erase.mp hi).1
      have eq : insert j U=T := Finset.insert_erase inT
      exact Or.inl ⟨U,mem_pos.mpr ⟨us,w,wk,(strict_insert fresh us w).1.mp (eq.symm ▸ ww)⟩,eq⟩
    · have ts : T⊆S := by
        intro i hi
        exact (Finset.mem_insert.mp (sub hi)).resolve_left (fun e => inT (e ▸ hi))
      exact Or.inr (mem_neg.mpr ⟨ts,w,wk,(strict_insert fresh ts w).2.mp ww⟩)
  · rintro (⟨U,hU,rfl⟩|hT)
    · obtain ⟨sub,w,wk,ww⟩ := mem_pos.mp hU
      exact mem_regions.mpr ⟨Finset.insert_subset_insert _ sub,w,wk,(strict_insert fresh sub w).1.mpr ww⟩
    · obtain ⟨sub,w,wk,ww⟩ := mem_neg.mp hT
      exact mem_regions.mpr ⟨sub.trans (Finset.subset_insert ..),w,wk,(strict_insert fresh sub w).2.mpr ww⟩

theorem card_halves {P N : Finset (Finset ι)} {j : ι}
    (hp : ∀T∈P, j∉T) (hn : ∀T∈N, j∉T) : (halves P N j).card=P.card+N.card := by
  have dis : Disjoint (P.image (insert j)) N := by
    apply Finset.disjoint_left.mpr
    intro T hT hN
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hT
    exact hn _ hN (Finset.mem_insert_self ..)
  have inj : (P : Set (Finset ι)).InjOn (insert j) := by
    intro T ht U hu eq
    simpa [Finset.erase_insert (hp T ht),Finset.erase_insert (hp U hu)] using
      congrArg (fun X : Finset ι => X.erase j) eq
  rw [halves,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj]

theorem region_recurrence {A : Forms ι V} {S : Finset ι} {K : Submodule ℝ V} {j : ι}
    (fresh : j∉S) (nonzero : ∃ z∈K, 0<A j z) :
    (regions A (insert j S) K).card=(regions A S K).card+(regions A S (K ⊓ (A j).ker)).card := by
  have both : positive A S K j ∩ negative A S K j = regions A S (K ⊓ (A j).ker) := by
    ext T
    rw [Finset.mem_inter]
    exact ⟨fun ⟨p,n⟩ => sides_slice p n,slice_sides nonzero⟩
  rw [regions_halves fresh,card_halves (fun _ ht hj => fresh ((mem_pos.mp ht).1 hj))
    (fun _ ht hj => fresh ((mem_neg.mp ht).1 hj)),← sides_union nonzero,← both]
  exact (Finset.card_union_add_card_inter ..).symm

def walls (A : Forms ι V) (S T : Finset ι) (K : Submodule ℝ V) :=
  S.filter (fun j => ∃ w∈K, A j w=0 ∧ strict A (S.erase j) T w)

theorem wall_count {A : Forms ι V} {S : Finset ι} {K : Submodule ℝ V} {j : ι}
    (fresh : j∉S) (nonzero : ∃ z∈K, 0<A j z) :
    ((regions A (insert j S) K).filter (fun T => j∈walls A (insert j S) T K)).card =
      2*(regions A S (K ⊓ (A j).ker)).card := by
  let R := regions A S (K ⊓ (A j).ker)
  have eq : ((regions A (insert j S) K).filter (fun T => j∈walls A (insert j S) T K)) = halves R R j := by
    ext T
    rw [Finset.mem_filter,regions_halves fresh,in_halves,in_halves]
    have erase : (insert j S).erase j=S := Finset.erase_insert fresh
    have sw (U : Finset ι) (w : V) : strict A S (insert j U) w ↔ strict A S U w := by
      unfold strict
      apply forall₂_congr
      intro i hi
      have ne : i≠j := fun e => fresh (e ▸ hi)
      simp [oriented,ne]
    constructor
    · rintro ⟨hT,hw⟩
      obtain ⟨_,w,wk,zero,hs⟩ := Finset.mem_filter.mp hw
      rw [erase] at hs
      rcases hT with ⟨U,hU,rfl⟩|hU
      · exact Or.inl ⟨U,mem_regions.mpr ⟨(mem_pos.mp hU).1,w,⟨wk,zero⟩,(sw U w).mp hs⟩,rfl⟩
      · exact Or.inr (mem_regions.mpr ⟨(mem_neg.mp hU).1,w,⟨wk,zero⟩,hs⟩)
    · rintro (⟨U,hU,rfl⟩|hU)
      · obtain ⟨_,w,⟨wk,zero⟩,hs⟩ := mem_regions.mp hU
        exact ⟨Or.inl ⟨U,(slice_sides nonzero hU).1,rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,w,wk,zero,erase.symm ▸ (sw U w).mpr hs⟩⟩
      · obtain ⟨_,w,⟨wk,zero⟩,hs⟩ := mem_regions.mp hU
        exact ⟨Or.inr (slice_sides nonzero hU).2,
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,w,wk,zero,erase.symm ▸ hs⟩⟩
  have avoid : ∀ U∈R, j∉U := fun _ h hj => fresh ((mem_regions.mp h).1 hj)
  rw [eq,card_halves avoid avoid,two_mul]

end Erdos101Chambers

/- Each sign chamber of an essential rank-three arrangement has at least
three walls. The proof uses a minimal subfamily of closed linear inequalities. -/
noncomputable section
namespace Erdos101Chambers
open Finset
open scoped Classical
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

def weak (A : Forms ι V) (S T : Finset ι) (w : V) := ∀ i∈S, 0 ≤ oriented A T i w

lemma oriented_zero {A : Forms ι V} {T : Finset ι} {i : ι} {w : V} :
    oriented A T i w=0 ↔ A i w=0 := by by_cases h : i∈T <;> simp [oriented,h]

theorem three_walls {A : Forms ι V} {K : Submodule ℝ V} {S T : Finset ι}
    (region : T∈regions A S K)
    (pair : ∀ j∈S, ∀ i∈S, i≠j → ∃ z∈K, A j z=0 ∧ A i z≠0)
    (essential : ∀ J⊆S, J.card≤2 →
      ∃ z∈K, (∀ j∈J, A j z=0) ∧ ∃ i∈S, A i z≠0) :
    3 ≤ (walls A S T K).card := by
  classical
  obtain ⟨_,x,xk,sx⟩ := mem_regions.mp region
  let good (J : Finset ι) := ∀ w∈K, weak A J T w → weak A S T w
  let choices := S.powerset.filter good
  have mem (J : Finset ι) : J∈choices ↔ J⊆S ∧ good J := by simp [choices]
  have start : S∈choices := (mem S).mpr ⟨Finset.Subset.rfl,fun _ _ h => h⟩
  obtain ⟨J,inJ,minJ⟩ := choices.exists_min_image Finset.card ⟨S,start⟩
  obtain ⟨sub,suff⟩ := (mem J).mp inJ
  have enough : 3≤J.card := by
    by_contra! small
    obtain ⟨z,zk,zero,i,is,nonzero⟩ := essential J sub (by omega)
    have z0 (j) (hj : j∈J) : oriented A T j z=0 := oriented_zero.mpr (zero j hj)
    have plus := suff z zk (fun j hj => (z0 j hj).ge) i is
    have minus := suff (-z) (K.neg_mem zk) (fun j hj => by simp [z0 j hj]) i is
    rw [map_neg] at minus
    exact nonzero (oriented_zero.mp (le_antisymm (by linarith) plus))
  apply enough.trans (Finset.card_le_card _)
  intro j hj
  have js := sub hj
  have notgood : ¬good (J.erase j) := by
    intro g
    have smaller := minJ _ ((mem _).mpr ⟨(Finset.erase_subset ..).trans sub,g⟩)
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hj)) smaller
  change ¬∀ v∈K, weak A (J.erase j) T v → weak A S T v at notgood
  push Not at notgood
  obtain ⟨v,vk,weakv,bad⟩ := notgood
  have jv : oriented A T j v<0 := by
    by_contra! h
    apply bad (suff v vk _)
    intro i hi
    by_cases e : i=j
    · simpa [e] using h
    · exact weakv i (Finset.mem_erase.mpr ⟨e,hi⟩)
  let w := (oriented A T j x) • v+(-(oriented A T j v)) • x
  have wk : w∈K := K.add_mem (K.smul_mem _ vk) (K.smul_mem _ xk)
  have jzero : oriented A T j w=0 := by simp [w]; ring
  have other : strict A (J.erase j) T w := by
    intro i hi
    simpa [w] using add_pos_of_nonneg_of_pos (mul_nonneg (sx j js).le (weakv i hi))
      (mul_pos (neg_pos.mpr jv) (sx i (sub (Finset.mem_erase.mp hi).2)))
  have weakw : weak A S T w := by
    apply suff w wk
    intro i hi
    by_cases e : i=j
    · simpa [e] using jzero.ge
    · exact (other i (Finset.mem_erase.mpr ⟨e,hi⟩)).le
  refine Finset.mem_filter.mpr ⟨js,w,wk,oriented_zero.mp jzero,?_⟩
  intro i hi
  obtain ⟨ne,is⟩ := Finset.mem_erase.mp hi
  apply lt_of_le_of_ne (weakw i is)
  intro eq
  obtain ⟨z,zk,jz,iz⟩ := pair j js i is ne
  have iz' : oriented A T i z≠0 := fun h => iz (oriented_zero.mp h)
  have dir : ∃ u∈K, oriented A T j u=0 ∧ oriented A T i u<0 := by
    rcases lt_or_gt_of_ne iz' with h|h
    · exact ⟨z,zk,oriented_zero.mpr jz,h⟩
    · exact ⟨-z,K.neg_mem zk,by simp [(oriented_zero.mpr jz : oriented A T j z=0)],by simpa using neg_neg_of_pos h⟩
  obtain ⟨u,uk,ju,iu⟩ := dir
  obtain ⟨t,ht,step⟩ := perturb A other u
  have all := suff (w+t • u) (K.add_mem wk (K.smul_mem _ uk)) (by
    intro k hk
    by_cases e : k=j
    · subst k; simp [jzero,ju]
    · exact (step k (Finset.mem_erase.mpr ⟨e,hk⟩)).le)
  have fail := all i is
  simp [← eq] at fail
  exact (mul_neg_of_pos_of_neg ht iu).not_ge fail

end Erdos101Chambers

/- Count the signs of affine functions constrained to vanish on a point,
or on a pair of points, in the real plane. -/
noncomputable section
namespace Erdos101PlaneChambers
open Erdos101Chambers EuclideanGeometry Finset
open scoped Classical
abbrev Weight := Fin 3 → ℝ
abbrev Line := AffineSubspace ℝ ℝ²

def ev (p : ℝ²) : Weight →ₗ[ℝ] ℝ where
  toFun w := w 0+p 0*w 1+p 1*w 2
  map_add' u v := by simp; ring
  map_smul' t w := by simp; ring

def normal (p q : ℝ²) : Weight := ![p 0*q 1-q 0*p 1,p 1-q 1,q 0-p 0]

lemma ev_apply (p : ℝ²) (w : Weight) : ev p w=w 0+p 0*w 1+p 1*w 2 := rfl

@[simp] lemma first_zero (p q : ℝ²) : ev p (normal p q)=0 := by simp [ev_apply,normal]; ring
@[simp] lemma second_zero (p q : ℝ²) : ev q (normal p q)=0 := by simp [ev_apply,normal]; ring

lemma separates {p q : ℝ²} (ne : p≠q) : ∃ z∈(ev p).ker, 0<ev q z := by
  have dir : ∃ z∈(ev p).ker, ev q z≠0 := by
    by_cases nx : p 0=q 0
    · have ny : p 1≠q 1 := by intro eq; apply ne; ext i; fin_cases i <;> assumption
      refine ⟨![-p 1,0,1],?_,?_⟩
      · change -p 1+p 0*0+p 1*1=0; ring
      · change -p 1+q 0*0+q 1*1≠0; intro eq; apply ny; linarith
    · refine ⟨![-p 0,1,0],?_,?_⟩
      · change -p 0+p 0*1+p 1*0=0; ring
      · change -p 0+q 0*1+q 1*0≠0; intro eq; apply nx; linarith
  obtain ⟨z,zp,zq⟩ := dir
  rcases lt_or_gt_of_ne zq with h|h
  · exact ⟨-z,(ev p).ker.neg_mem zp, by rw [map_neg]; linarith⟩
  · exact ⟨z,zp,h⟩

theorem two_kernels {p q : ℝ²} (ne : p≠q) {w : Weight} (pzero : ev p w=0) (qzero : ev q w=0) :
    ∃ t : ℝ, w=t • normal p q := by
  rw [ev_apply] at pzero qzero
  by_cases xeq : q 0=p 0
  · have dy : p 1-q 1≠0 := by
      apply sub_ne_zero.mpr; intro he; apply ne; ext i; fin_cases i
      · exact xeq.symm
      · exact he
    have z : w 2=0 := by
      apply (mul_eq_zero.mp (show (p 1-q 1)*w 2=0 by rw [xeq] at qzero; linarith only [pzero,qzero])).resolve_left dy
    refine ⟨w 1/(p 1-q 1),?_⟩
    ext i; fin_cases i <;> simp [normal,z,xeq] at * <;> field_simp [dy]; linear_combination (p 1-q 1)*pzero
  · have dx := sub_ne_zero.mpr xeq
    refine ⟨w 2/(q 0-p 0),?_⟩
    ext i; fin_cases i <;> simp [normal] <;> field_simp [dx] <;>
      first | linear_combination q 0*pzero-p 0*qzero | linear_combination qzero-pzero

theorem on_line {p q r : ℝ²} (ne : p≠q) : ev r (normal p q)=0 ↔ r∈line[ℝ,p,q] := by
  change p 0*q 1-q 0*p 1+r 0*(p 1-q 1)+r 1*(q 0-p 0)=0 ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro h
    by_cases xeq : q 0=p 0
    · have dy : q 1-p 1≠0 := by
        apply sub_ne_zero.mpr; intro he; apply ne; ext i; fin_cases i <;> symm <;> assumption
      have rx : r 0=p 0 := by
        apply sub_eq_zero.mp ((mul_eq_zero.mp (show (r 0-p 0)*(q 1-p 1)=0 by rw [xeq] at h; linear_combination -h)).resolve_right dy)
      refine ⟨(r 1-p 1)/(q 1-p 1),?_⟩
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module,xeq,rx] <;> field_simp [dy] <;> ring
    · have dx := sub_ne_zero.mpr xeq
      refine ⟨(r 0-p 0)/(q 0-p 0),?_⟩
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> field_simp [dx] <;>
        first | linear_combination -h | ring
  · rintro ⟨t,rfl⟩
    simp [AffineMap.lineMap_apply_module]
    ring

private lemma strict_signs {S T : Finset ℝ²} {w : Weight} (sub : T⊆S) (h : strict ev S T w) :
    T = S.filter (fun i => 0 < ev i w) := by
  ext i
  rw [Finset.mem_filter]
  by_cases hi : i∈T
  · have := h i (sub hi)
    exact ⟨fun _ => ⟨sub hi,by simpa [oriented,hi] using this⟩,fun _ => hi⟩
  · refine ⟨fun a => False.elim (hi a),?_⟩
    rintro ⟨is,pos⟩
    have neg : ev i w<0 := by simpa [oriented,hi] using h i is
    exact False.elim ((lt_asymm neg pos))

private lemma signs_strict {S : Finset ℝ²} {w : Weight} (h : ∀i∈S, ev i w≠0) :
    strict ev S (S.filter (fun i => 0 < ev i w)) w := by
  intro i hi
  rcases lt_or_gt_of_ne (h i hi) with neg|pos
  · simp [oriented,hi,not_lt_of_gt neg,neg]
  · simp [oriented,hi,pos]

def pencil (p : ℝ²) (I : Finset ℝ²) := I.image (fun q => line[ℝ,p,q])

theorem double_count {p q : ℝ²} (ne : p≠q) {I : Finset ℝ²} (nonempty : I.Nonempty)
    (fresh : p∉I) :
    (regions ev I ((ev p).ker ⊓ (ev q).ker)).card =
      if line[ℝ,p,q]∈pencil p I then 0 else 2 := by
  classical
  have member (i : ℝ²) (hi : i∈I) : i∈line[ℝ,p,q] ↔ line[ℝ,p,i]=line[ℝ,p,q] := by
    constructor
    · intro h; exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) h (fun he => fresh (he ▸ hi))
    · intro h; exact h ▸ right_mem_affineSpan_pair ℝ p i
  by_cases repeated : line[ℝ,p,q] ∈ pencil p I
  · rw [if_pos repeated,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨_,w,⟨wp,wq⟩,sw⟩ := mem_regions.mp hT
    obtain ⟨t,rfl⟩ := two_kernels ne wp wq
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp repeated
    have e : ev i (normal p q)=0 := (on_line ne).mpr ((member i hi).mpr eq)
    have h := sw i hi
    by_cases z : i∈T <;> simp [oriented,z,e,map_smul] at h
  · rw [if_neg repeated]
    let n := normal p q
    let P := I.filter (fun i => 0<ev i n)
    let N := I.filter (fun i => ev i n<0)
    have nz (i) (hi : i∈I) : ev i n≠0 := fun e =>
      repeated (Finset.mem_image.mpr ⟨i,hi,(member i hi).mp ((on_line ne).mp e)⟩)
    have seteq : regions ev I ((ev p).ker ⊓ (ev q).ker)={P,N} := by
      ext T
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨sub,w,⟨wp,wq⟩,sw⟩ := mem_regions.mp h
        obtain ⟨t,rfl⟩ := two_kernels ne wp wq
        have eq := strict_signs sub sw
        rcases lt_trichotomy t 0 with ht|rfl|ht
        · right; rw [eq]; apply Finset.filter_congr; intro i _
          change 0 < ev i (t • n) ↔ ev i n < 0
          rw [map_smul]; change 0 < t*ev i n ↔ _
          simp [mul_pos_iff,ht,not_lt_of_gt ht]
        · obtain ⟨i,hi⟩ := nonempty
          have h := sw i hi
          simp at h
        · left; rw [eq]; apply Finset.filter_congr; intro i _
          change 0 < ev i (t • n) ↔ 0 < ev i n
          rw [map_smul]; exact mul_pos_iff_of_pos_left ht
      · rintro (rfl|rfl)
        · exact mem_regions.mpr ⟨Finset.filter_subset ..,n,⟨first_zero ..,second_zero ..⟩,signs_strict nz⟩
        · have same : N=I.filter (fun i => 0<ev i (-n)) := by simp only [map_neg,neg_pos]; rfl
          rw [same]
          exact mem_regions.mpr ⟨Finset.filter_subset ..,-n,
            ⟨(ev p).ker.neg_mem (first_zero ..),(ev q).ker.neg_mem (second_zero ..)⟩,
            signs_strict (fun i hi => by simpa only [map_neg,neg_ne_zero] using nz i hi)⟩
    have pn : P≠N := by
      obtain ⟨i,hi⟩ := nonempty
      intro he
      have m : i∈P ↔ i∈N := he ▸ Iff.rfl
      change i∈I.filter (fun k => 0<ev k n) ↔ i∈I.filter (fun k => ev k n<0) at m
      simp only [Finset.mem_filter,hi,true_and] at m
      rcases lt_or_gt_of_ne (nz i hi) with neg|pos
      · exact (lt_asymm neg (m.mpr neg))
      · exact (lt_asymm pos (m.mp pos))
    rw [seteq,Finset.card_pair pn]

theorem pencil_regions (p : ℝ²) (I : Finset ℝ²) (fresh : p∉I) (nonempty : I.Nonempty) :
    (regions ev I (ev p).ker).card=2*(pencil p I).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at nonempty
  | @insert q I new ih =>
    have notq : p≠q := fun h => fresh (h ▸ Finset.mem_insert_self ..)
    have notI : p∉I := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [region_recurrence new (separates notq)]
    by_cases any : I.Nonempty
    · rw [ih notI any,double_count notq any notI]
      have add : pencil p (insert q I)=insert (line[ℝ,p,q]) (pencil p I) := Finset.image_insert ..
      rw [add]
      by_cases rep : line[ℝ,p,q]∈pencil p I
      · rw [if_pos rep,Finset.insert_eq_of_mem rep,Nat.add_zero]
      · rw [if_neg rep,Finset.card_insert_of_notMem rep]; omega
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp any
      simp [pencil]

end Erdos101PlaneChambers

/- Melchior's inequality for arbitrary finite noncollinear real point sets.
The enumeration uses sign regions of affine functions and their walls. -/

noncomputable section
namespace Erdos101Melchior
open Erdos101Chambers Erdos101PlaneChambers EuclideanGeometry Finset
open scoped Classical

def determined (S : Finset ℝ²) : Finset Line := S.offDiag.image (fun e => line[ℝ,e.1,e.2])
def incident (S : Finset ℝ²) (L : Line) := S.filter (fun p => p∈L)
def mult (S : Finset ℝ²) (L : Line) := (incident S L).card
def excess (I : Finset ℝ²) (L : Line) := mult I L-1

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

theorem mult_two {S : Finset ℝ²} {L : Line} (hL : L∈determined S) : 2 ≤ mult S L := by
  obtain ⟨a,ha,b,hb,ne,rfl⟩ := mem_determined.mp hL
  exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩,
    b,Finset.mem_filter.mpr ⟨hb,right_mem_affineSpan_pair ..⟩,ne⟩

private theorem through_insert {I S : Finset ℝ²} {p : ℝ²} (sub : I⊆S) (ps : p∈S) (new : p∉I) :
    (determined S).filter (fun L => p∈L ∧ (incident I L).Nonempty) = pencil p I := by
  ext L
  constructor
  · intro h
    obtain ⟨ld,pl,q,hq⟩ := Finset.mem_filter.mp h
    obtain ⟨qi,ql⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_image.mpr ⟨q,qi,unique_line ld pl ql (fun e => new (e ▸ qi))⟩
  · intro h
    obtain ⟨q,qi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨mem_determined.mpr ⟨p,ps,q,sub qi,fun e => new (e ▸ qi),rfl⟩,
      left_mem_affineSpan_pair ..,q,Finset.mem_filter.mpr ⟨qi,right_mem_affineSpan_pair ..⟩⟩

private theorem excess_insert {S I : Finset ℝ²} {p : ℝ²} (sub : I⊆S) (ps : p∈S) (new : p∉I) :
    (∑ L∈determined S, excess (insert p I) L)=(∑ L∈determined S, excess I L)+(pencil p I).card := by
  have step (L : Line) :
      excess (insert p I) L = excess I L + if p∈L ∧ (incident I L).Nonempty then 1 else 0 := by
    by_cases pl : p∈L
    · have new' : p∉incident I L := fun h => new (Finset.mem_filter.mp h).1
      have ins : incident (insert p I) L=insert p (incident I L) := by simp [incident,Finset.filter_insert,pl]
      rw [excess,mult,ins,Finset.card_insert_of_notMem new']
      unfold excess mult
      by_cases h : (incident I L).Nonempty
      · simp [pl,h]
      · simp [pl,Finset.not_nonempty_iff_eq_empty.mp h]
    · have ins : incident (insert p I) L=incident I L := by simp [incident,Finset.filter_insert,pl]
      simp [excess,mult,ins,pl]
  simp_rw [step]
  rw [Finset.sum_add_distrib,← through_insert sub ps new]
  simp

theorem full_regions {S I : Finset ℝ²} (sub : I⊆S) (nonempty : I.Nonempty) :
    (regions ev I ⊤).card=2+2*∑ L∈determined S, excess I L := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at nonempty
  | @insert p I new ih =>
    have nz : ∃ w∈(⊤ : Submodule ℝ Weight), 0<ev p w := ⟨![1,0,0],Submodule.mem_top,by simp [ev_apply]⟩
    have ps := sub (Finset.mem_insert_self ..)
    have ins := (Finset.subset_insert p I).trans sub
    rw [region_recurrence new nz,top_inf_eq]
    by_cases any : I.Nonempty
    · rw [ih ins any,pencil_regions p I new any,excess_insert ins ps new]
      omega
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp any
      have zero (L : Line) : excess {p} L=0 := by by_cases h : p∈L <;> simp [excess,mult,incident,Finset.filter_singleton,h]
      simp [zero]

theorem full_pencil {S : Finset ℝ²} {p : ℝ²} (ps : p∈S) :
    pencil p (S.erase p)=(determined S).filter (fun L => p∈L) := by
  rw [← through_insert (Finset.erase_subset ..) ps (Finset.notMem_erase p S)]
  apply Finset.filter_congr
  intro L hl
  constructor
  · exact And.left
  · intro pl
    obtain ⟨a,ha,b,hb,ne,rfl⟩ := mem_determined.mp hl
    refine ⟨pl,?_⟩
    by_cases e : a=p
    · exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun eq => ne (e.trans eq.symm),hb⟩,
        right_mem_affineSpan_pair ..⟩⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e,ha⟩,left_mem_affineSpan_pair ..⟩⟩

def noncollinear (S : Finset ℝ²) := ∀ p∈S, ∀ q∈S, p≠q → ∃ r∈S, r∉line[ℝ,p,q]

theorem wall_minimum {S T : Finset ℝ²} (two : 2≤S.card) (noncol : noncollinear S)
    (ht : T∈regions ev S ⊤) : 3≤(walls ev S T ⊤).card := by
  apply three_walls ht
  · intro j _ i _ ne
    obtain ⟨z,jz,iz⟩ := separates ne.symm
    exact ⟨z,Submodule.mem_top,jz,iz.ne'⟩
  · intro J js small
    obtain ⟨B,jb,bs,size⟩ := Finset.exists_subsuperset_card_eq js small two
    obtain ⟨p,q,ne,rfl⟩ := Finset.card_eq_two.mp size
    obtain ⟨r,rs,rl⟩ := noncol p (bs (by simp)) q (bs (by simp)) ne
    refine ⟨normal p q,Submodule.mem_top,?_,r,rs,fun h => rl ((on_line ne).mp h)⟩
    intro i hi
    have e := jb hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl
    · exact first_zero ..
    · exact second_zero ..

theorem chamber_bound {S : Finset ℝ²} (two : 2≤S.card) (noncol : noncollinear S) :
    3*(2+2*∑ L∈determined S, excess S L) ≤ 4*∑ L∈determined S, mult S L := by
  let R := regions ev S ⊤
  have lower : 3*R.card ≤ ∑ T∈R, (walls ev S T ⊤).card := by
    calc 3*R.card = ∑ _T∈R, 3 := by simp [Nat.mul_comm]
         _ ≤ _ := Finset.sum_le_sum fun T ht => wall_minimum two noncol ht
  have right (p : ℝ²) (ps : p∈S) :
      (R.filter (fun T => p∈walls ev S T ⊤)).card =
        4*((determined S).filter (fun L => p∈L)).card := by
    have any : (S.erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ps]; omega)
    have nz : ∃ w∈(⊤ : Submodule ℝ Weight), 0<ev p w := ⟨![1,0,0],Submodule.mem_top,by simp [ev_apply]⟩
    have eq := wall_count (S := S.erase p) (Finset.notMem_erase p S) nz
    rw [Finset.insert_erase ps,top_inf_eq,pencil_regions p _ (Finset.notMem_erase p S) any,full_pencil ps] at eq
    exact eq.trans (by omega)
  have swap : (∑ T∈R, (walls ev S T ⊤).card)=∑ p∈S, (R.filter (fun T => p∈walls ev S T ⊤)).card := by
    have keep (T : Finset ℝ²) : walls ev S T ⊤ = S.filter (fun p => p∈walls ev S T ⊤) := by
      ext p; simp [walls]
    conv_lhs => arg 2; ext T; rw [keep T]
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have swap' : (∑ p∈S, ((determined S).filter (fun L => p∈L)).card) = ∑ L∈determined S, mult S L :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p∈L)
  rw [swap,Finset.sum_congr rfl right,← Finset.mul_sum,swap'] at lower
  change 3*(regions ev S ⊤).card ≤ _ at lower
  rwa [full_regions (Finset.Subset.rfl (s:=S)) (Finset.card_pos.mp (by omega))] at lower

end Erdos101Melchior

/- The classical Melchior inequality, the exact pair partition, and an
unconditional finite bound on the precise maximum in Erdős problem 101. -/

noncomputable section
namespace Erdos101Melchior
open Erdos101PlaneChambers EuclideanGeometry Finset
open scoped Classical

def count (S : Finset ℝ²) (k : ℕ) := ((determined S).filter (fun L => mult S L=k)).card

theorem count_eq (S : Finset ℝ²) (k : ℕ) : count S k=(linesWithPointsFor k (S : Set ℝ²)).ncard := by
  have eq : (↑((determined S).filter (fun L => mult S L=k)) : Set Line)=linesWithPointsFor k (S : Set ℝ²) := by
    ext L
    have coe : (incident S L : Set ℝ²)=(L : Set ℝ²) ∩ S := by ext p; simp [incident,and_comm]
    simp only [Finset.mem_coe,Finset.mem_filter,mem_determined,linesWithPointsFor,Set.mem_ofPred_eq,
      mult,← Set.ncard_coe_finset,coe]
    simp [exists_prop]
  rw [← eq,Set.ncard_coe_finset,count]

theorem melchior {S : Finset ℝ²} (two : 2≤S.card) (noncol : noncollinear S) :
    3+(∑ L∈determined S, (mult S L-3)) ≤ count S 2 := by
  let D := determined S
  have e (L : Line) (hl : L∈D) : mult S L=excess S L+1 := by
    have := mult_two hl
    unfold excess
    omega
  have eSum : (∑ L∈D, mult S L)=(∑ L∈D, excess S L)+D.card := by
    rw [Finset.sum_congr rfl e,Finset.sum_add_distrib]; simp
  have ch := chamber_bound two noncol
  change 3*(2+2*∑ L∈D, excess S L) ≤ 4*∑ L∈D, mult S L at ch
  have arith : 3+∑ L∈D, mult S L ≤ 3*D.card := by omega
  have localEq (L : Line) (hl : L∈D) :
      mult S L+(if mult S L=2 then 1 else 0)=3+(mult S L-3) := by
    have := mult_two hl
    split_ifs <;> omega
  have total := Finset.sum_congr (s₁:=D) rfl localEq
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have count' : (∑ L∈D, if mult S L=2 then 1 else 0)=count S 2 := by simp [count,D]
  rw [count'] at total
  change 3+∑ L∈D, (mult S L-3) ≤ count S 2
  omega

theorem pairs_partition (S : Finset ℝ²) : (∑ L∈determined S, mult S L*(mult S L-1))=S.card*(S.card-1) := by
  let make (e : ℝ² × ℝ²) := line[ℝ,e.1,e.2]
  have fiber (L : Line) (hL : L∈determined S) :
      S.offDiag.filter (fun e => make e=L)=(incident S L).offDiag := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_offDiag,incident]
    constructor
    · rintro ⟨⟨ha,hb,ne⟩,he⟩
      exact ⟨⟨ha,he ▸ left_mem_affineSpan_pair ℝ a b⟩,⟨hb,he ▸ right_mem_affineSpan_pair ℝ a b⟩,ne⟩
    · rintro ⟨⟨ha,al⟩,⟨hb,bl⟩,ne⟩
      exact ⟨⟨ha,hb,ne⟩,unique_line hL al bl ne⟩
  have eq := Finset.card_eq_sum_card_image make S.offDiag
  change S.offDiag.card=∑ L∈determined S, (S.offDiag.filter (fun e => make e=L)).card at eq
  rw [Finset.sum_congr rfl (fun L hl => congrArg Finset.card (fiber L hl))] at eq
  simpa only [mult,Finset.offDiag_card,Nat.mul_sub_left_distrib,Nat.mul_one] using eq.symm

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

theorem capped_noncollinear {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (five : 5≤S.card) :
    noncollinear S := by
  intro p _ q _ _
  by_contra! inside
  have eq : incident S (line[ℝ,p,q])=S := Finset.filter_true_of_mem (fun i hi => inside i hi)
  have h := capped (a:=p) (b:=q) hcap
  rw [mult,eq] at h
  omega

theorem capped_ordinary {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (five : 5≤S.card) :
    3+count S 4 ≤ count S 2 := by
  have main := melchior (by omega : 2≤S.card) (capped_noncollinear hcap five)
  have same (L : Line) (hl : L∈determined S) : mult S L-3=(if mult S L=4 then 1 else 0) := by
    obtain ⟨a,_,b,_,_,rfl⟩ := mem_determined.mp hl
    have h := capped (a:=a) (b:=b) hcap
    split_ifs <;> omega
  simpa [Finset.sum_congr rfl same,count] using main

theorem capped_partition {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) :
    2*count S 2+6*count S 3+12*count S 4=S.card*(S.card-1) := by
  have localEq (L : Line) (hl : L∈determined S) : mult S L*(mult S L-1) =
      2*(if mult S L=2 then 1 else 0)+6*(if mult S L=3 then 1 else 0)+12*(if mult S L=4 then 1 else 0) := by
    have lo := mult_two hl
    obtain ⟨a,_,b,_,_,rfl⟩ := mem_determined.mp hl
    have hi := capped (a:=a) (b:=b) hcap
    interval_cases v : mult S (line[ℝ,a,b]) <;> decide
  have sum := pairs_partition S
  rw [Finset.sum_congr rfl localEq] at sum
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,count] using sum

theorem real_four_bound {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (five : 5≤S.card) :
    14*count S 4+6*count S 3+6 ≤ S.card*(S.card-1) := by
  have ord := capped_ordinary hcap five
  have all := capped_partition hcap
  omega

theorem max_four_bound (n : ℕ) (five : 5≤n) : 14*Erdos101.numLinesWithFourPointMax n+6 ≤ n*(n-1) := by
  have six : 6≤n*(n-1) := (show 6≤5*4 by decide).trans (Nat.mul_le_mul five (by omega))
  suffices bound : Erdos101.numLinesWithFourPointMax n ≤ (n*(n-1)-6)/14 by omega
  apply csSup_le'
  rintro b ⟨S,hs,fin,cap,rfl⟩
  let T := fin.toFinset
  have eq : (T : Set ℝ²)=S := fin.coe_toFinset
  have size : T.card=n := by simpa [T,← Set.ncard_eq_toFinset_card] using hs
  have main := real_four_bound (S:=T) (eq.symm ▸ cap) (size.symm ▸ five)
  rw [count_eq T 4,eq,size] at main
  omega

end Erdos101Melchior

/- A bounded sample distinguishes separated half-plane sign patterns. -/

noncomputable section
namespace Erdos101SidePacking
open Finset Filter
open scoped Classical Topology

variable {X ι : Type*} [Fintype X]

def differing (r : ι → X → Bool) (a b : ι) := univ.filter (fun x => r a x≠r b x)

theorem differing_swap (r : ι → X → Bool) (a b : ι) : differing r a b=differing r b a := by
  ext x; simp [differing,ne_comm]

def close (r : ι → X → Bool) (s : ℕ) (a b : ι) := s*(differing r a b).card ≤ Fintype.card X

private lemma choose_length (s : ℕ) (pos : 0 < s) : ∃k : ℕ, 1 ≤ k ∧
    (3+(k:ℝ)^2)^2*(1-1/(s:ℝ))^k<1 := by
  let u : ℝ := 1-1/(s:ℝ)
  have sp : (1:ℝ) ≤ s := by exact_mod_cast pos
  have un : 0≤u := by dsimp [u]; have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) sp; linarith
  have ul : u<1 := by
    dsimp [u]
    have v : 0<1/(s:ℝ) := by positivity
    linarith
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 4 un ul
  obtain ⟨k,large,small⟩ := ((eventually_ge_atTop 1).and (lim.eventually_lt_const (by norm_num : (0:ℝ)<1/16))).exists
  refine ⟨k,large,?_⟩
  have kr : (1:ℝ) ≤ k := by exact_mod_cast large
  have pk : 1 ≤ (k:ℝ)^2 := one_le_pow₀ kr
  have bound : (3+(k:ℝ)^2)^2 ≤ (4*(k:ℝ)^2)^2 := by gcongr; linarith
  change (k:ℝ)^4*u^k<1/16 at small
  change (3+(k:ℝ)^2)^2*u^k<1
  calc _ ≤ (4*(k:ℝ)^2)^2*u^k := mul_le_mul_of_nonneg_right bound (pow_nonneg un _)
       _ = 16*((k:ℝ)^4*u^k) := by ring
       _ < 1 := by linarith

private def matchSamples (r : ι → X → Bool) (k : ℕ) (e : ι×ι) : Finset (Fin k → X) :=
  Fintype.piFinset (fun _ => univ.filter (fun x => r e.1 x=r e.2 x))

private theorem matches_card (r : ι → X → Bool) (k : ℕ) (e : ι×ι) :
    (matchSamples r k e).card=(univ.filter (fun x => r e.1 x=r e.2 x)).card^k := by
  rw [matchSamples,Fintype.card_piFinset]; simp

private theorem packing {r : ι → X → Bool} {s k : ℕ} (sp : 0 < s) (nonempty : 0<Fintype.card X)
    (rate : (3+(k:ℝ)^2)^2*(1-1/(s:ℝ))^k<1) (P : Finset ι)
    (growth : ∀f : Fin k → X, (P.image (fun a i => r a (f i))).card ≤ 2+k^2)
    (sep : ∀a∈P,∀b∈P,a≠b → ¬close r s a b) : P.card ≤ 2+k^2 := by
  by_contra! large
  obtain ⟨Q,qp,sz⟩ := Finset.exists_subset_card_eq (show 3+k^2 ≤ P.card by omega)
  have cover : (univ : Finset (Fin k → X)) ⊆ Q.offDiag.biUnion (matchSamples r k) := by
    intro f _
    by_contra miss
    have inject : Set.InjOn (fun a i => r a (f i)) (Q : Set ι) := by
      intro a ha b hb eq
      by_contra ne
      apply miss
      refine mem_biUnion.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ne⟩,Fintype.mem_piFinset.mpr ?_⟩
      intro i; exact mem_filter.mpr ⟨mem_univ _,congrFun eq i⟩
    have card := ((card_le_card (Finset.image_subset_image (f:=fun a i => r a (f i)) qp)).trans (growth f))
    rw [Finset.card_image_of_injOn inject,sz] at card
    omega
  let n : ℝ := Fintype.card X
  let u : ℝ := 1-1/(s:ℝ)
  have nr : 0<n := by dsimp [n]; exact_mod_cast nonempty
  have sr : (0:ℝ) < s := by exact_mod_cast sp
  have term (e : ι×ι) (he : e∈Q.offDiag) : ((matchSamples r k e).card:ℝ) ≤ (n*u)^k := by
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp he
    have far := sep _ (qp a) _ (qp b) ne
    change ¬s*(differing r e.1 e.2).card ≤ Fintype.card X at far
    have f : n<(s:ℝ)*((differing r e.1 e.2).card:ℝ) := by dsimp [n]; exact_mod_cast lt_of_not_ge far
    have split := card_filter_add_card_filter_not (s:=(univ : Finset X)) (fun x => r e.1 x=r e.2 x)
    rw [card_univ] at split
    have realSum : ((univ.filter (fun x => r e.1 x=r e.2 x)).card:ℝ)+(differing r e.1 e.2).card=n := by dsimp [n,differing]; exact_mod_cast split
    rw [matches_card,Nat.cast_pow]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have part : n/(s:ℝ) ≤ (differing r e.1 e.2).card := (div_le_iff₀ sr).mpr (by linarith)
    dsimp [u]; rw [mul_sub,mul_one,mul_one_div]; linarith
  have first := (card_le_card cover).trans (card_biUnion_le ..)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at first
  have base : n^k ≤ ∑ e∈Q.offDiag, ((matchSamples r k e).card:ℝ) := by dsimp [n]; exact_mod_cast first
  have uni : 0≤u := by
    dsimp [u]; have : (1:ℝ) ≤ s := by exact_mod_cast sp
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) this
    linarith
  have pairs : (Q.offDiag.card : ℝ) ≤ (3+(k:ℝ)^2)^2 := by
    exact_mod_cast (show Q.offDiag.card ≤ (3+k^2)^2 by rw [offDiag_card,sz,pow_two (3+k^2)]; omega)
  have upper : n^k ≤ n^k*((3+(k:ℝ)^2)^2*u^k) := calc
    _ ≤ _ := base
    _ ≤ ∑ _e∈Q.offDiag, (n*u)^k := sum_le_sum term
    _ = Q.offDiag.card*(n*u)^k := by simp
    _ ≤ (3+(k:ℝ)^2)^2*(n*u)^k := mul_le_mul_of_nonneg_right pairs (by positivity)
    _ = _ := by rw [mul_pow]; ring
  have bad := (mul_le_mul_iff_right₀ (pow_pos nr k)).mp (show n^k*1 ≤ n^k*((3+(k:ℝ)^2)^2*u^k) by simpa using upper)
  exact (not_lt_of_ge bad) rate

def sampleLength (s : ℕ) (sp : 0 < s) := (choose_length s sp).choose

def clusterConstant (s : ℕ) (sp : 0 < s) := 2+(sampleLength s sp)^2

/-- Some row agrees with a fixed positive fraction of the rows on all but
a 1/s fraction of the ground set. Only the quadratic trace bound is needed. -/
theorem dense_cluster (s : ℕ) (sp : 0 < s) (A : Finset ι) (r : ι → X → Bool)
    (an : A.Nonempty) (xn : 0<Fintype.card X)
    (growth : ∀k : ℕ, ∀f : Fin k → X, (A.image (fun a i => r a (f i))).card ≤ 2+k^2) :
    ∃a∈A,A.card ≤ clusterConstant s sp*(A.filter (close r s a)).card := by
  let k := sampleLength s sp
  have rate := (choose_length s sp).choose_spec.2
  let sep (B : Finset ι) := ∀a∈B,∀b∈B,a≠b → ¬close r s a b
  let good := A.powerset.filter sep
  have empty : ∅∈good := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [sep]⟩
  obtain ⟨B,bin,best⟩ := good.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨ba,apart⟩ := mem_filter.mp bin
  have sub := mem_powerset.mp ba
  have size := packing sp xn rate B (fun f =>
    (card_le_card (Finset.image_subset_image (f:=fun a i => r a (f i)) sub)).trans (growth k f)) apart
  let ball (a : ι) := A.filter (close r s a)
  have cover : A⊆B.biUnion ball := by
    intro a ha
    by_contra miss
    have far (b : ι) (hb : b∈B) : ¬close r s b a := fun h =>
      miss (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ha,h⟩⟩)
    have new : a∉B := by intro ab; apply far a ab; simp [close,differing]
    have dis : sep (insert a B) := by
      intro x hx y hy ne
      rcases mem_insert.mp hx with ex|hx'
      · subst x
        rcases mem_insert.mp hy with ey|hy'
        · exact False.elim (ne ey.symm)
        · unfold close
          rw [differing_swap r a y]
          exact far y hy'
      · rcases mem_insert.mp hy with ey|hy'
        · subst y; exact far x hx'
        · exact apart x hx' y hy' ne
    have admissible : insert a B∈good := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha sub),dis⟩
    have bad := best _ admissible
    rw [card_insert_of_notMem new] at bad; omega
  have bn : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at cover
    have t := cover an.choose_spec
    simp at t
  obtain ⟨a,ab,great⟩ := B.exists_max_image (fun a => (ball a).card) bn
  refine ⟨a,sub ab,?_⟩
  calc A.card ≤ (B.biUnion ball).card := card_le_card cover
       _ ≤ ∑ b∈B,(ball b).card := card_biUnion_le ..
       _ ≤ ∑ _b∈B,(ball a).card := sum_le_sum great
       _ = B.card*(ball a).card := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ size

end Erdos101SidePacking

/- A dense cluster of genuine lines with nearly identical signs on a real point set. -/

noncomputable section
namespace Erdos101SideGeometry
open EuclideanGeometry Erdos101PlaneChambers Erdos101Chambers Erdos101Melchior Erdos101SidePacking Finset Filter
open scoped Classical Topology

def formsPair (L : Line) (e : ℝ²×ℝ²) := e.1≠e.2 ∧ line[ℝ,e.1,e.2]=L

def chosen (L : Line) : ℝ²×ℝ² := if h : ∃e,formsPair L e then h.choose else (0,0)

def form (L : Line) := normal (chosen L).1 (chosen L).2

theorem zero_iff {S : Finset ℝ²} {L : Line} (proper : L∈determined S) (p : ℝ²) :
    ev p (form L)=0 ↔ p∈L := by
  obtain ⟨a,_,b,_,ne,eq⟩ := mem_determined.mp proper
  have some : ∃e,formsPair L e := ⟨(a,b),ne,eq⟩
  have pair : formsPair L (chosen L) := by simp only [chosen,dif_pos some]; exact some.choose_spec
  rw [form,on_line pair.1,pair.2]

/-- Make every zero positive with one small translation of a line. -/
theorem strictify (S : Finset ℝ²) (w : Weight) : ∃v : Weight, ∀p∈S,
    ev p v≠0 ∧ (0<ev p v ↔ 0≤ev p w) := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀p∈S, ev p w<0 → ev p w+t<0 := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases neg : ev p w<0
    · have cont : Continuous (fun t : ℝ => ev p w+t) := by fun_prop
      have h : ∀ᶠ t : ℝ in 𝓝 0, ev p w+t<0 :=
        cont.continuousAt (eventually_lt_nhds (show ev p w+0<0 by simpa using neg))
      exact h.mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (neg h).elim)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,tp,stay⟩ := (pos.and (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨w+![t,0,0],?_⟩
  intro p hp
  have val : ev p (w+![t,0,0])=ev p w+t := by rw [map_add]; simp [ev_apply]
  rw [val]
  rcases lt_or_ge (ev p w) 0 with hn|hp'
  · have v := stay p hp hn; exact ⟨v.ne,by constructor <;> intro h <;> linarith⟩
  · have v := add_pos_of_nonneg_of_pos hp' tp; exact ⟨v.ne',iff_of_true v hp'⟩

theorem region_bound (I : Finset ℝ²) : (regions ev I ⊤).card ≤ 2+I.card^2 := by
  by_cases any : I.Nonempty
  · rw [full_regions (S:=I) (Finset.Subset.refl _) any]
    apply Nat.add_le_add_left
    have each (L : Line) (hl : L∈determined I) : 2*excess I L ≤ mult I L*(mult I L-1) :=
      Nat.mul_le_mul_right _ (mult_two hl)
    calc
      _ = ∑ L∈determined I, 2*excess I L := Finset.mul_sum ..
      _ ≤ _ := sum_le_sum each
      _ = I.card*(I.card-1) := pairs_partition _
      _ ≤ I.card^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  · simp [not_nonempty_iff_eq_empty.mp any]

def side {S : Finset ℝ²} (L : Line) (p : S) := decide (0≤ev p.val (form L))

private theorem traces (S : Finset ℝ²) (A : Finset Line) (k : ℕ) (f : Fin k → S) :
    (A.image (fun L i => side L (f i))).card ≤ 2+k^2 := by
  let x (i : Fin k) := (f i).val
  let I := univ.image x
  let trace (T : Finset ℝ²) (i : Fin k) := decide (x i∈T)
  have sub : A.image (fun L i => side L (f i)) ⊆ (regions ev I ⊤).image trace := by
    intro a ha
    obtain ⟨L,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,valid⟩ := strictify I (form L)
    let T := I.filter (fun p => 0<ev p v)
    have represented : T∈regions ev I ⊤ := by
      refine mem_regions.mpr ⟨filter_subset ..,v,Submodule.mem_top,?_⟩
      intro p hp
      by_cases sign : 0<ev p v
      · have pt : p∈T := mem_filter.mpr ⟨hp,sign⟩
        simpa [oriented,pt] using sign
      · have pt : p∉T := fun h => sign (mem_filter.mp h).2
        have neg := lt_of_le_of_ne (le_of_not_gt sign) (valid p hp).1
        simpa [oriented,pt] using neg
    refine mem_image.mpr ⟨T,represented,?_⟩
    funext i
    have xi : x i∈I := mem_image_of_mem _ (mem_univ _)
    simp only [trace,side,T,mem_filter,xi,true_and,(valid (x i) xi).2,x]
  have length : I.card ≤ k := card_image_le.trans (by simp)
  exact (card_le_card sub).trans (card_image_le.trans ((region_bound I).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_left length 2) 2)))

def opposite (S : Finset ℝ²) (v w : Weight) := S.filter (fun p => ev p v*ev p w<0)

/-- A single chart, finite on the entire configuration, makes a positive
fraction of any chosen family of lines shallow. The bound is uniform in
the size and coordinates of the configuration. -/
theorem common_chart (s : ℕ) (sp : 0 < s) (S : Finset ℝ²) (A : Finset Line)
    (points : 0<S.card) (lines : A.Nonempty) :
    ∃v : Weight, (∀p∈S,ev p v≠0) ∧ ∃B⊆A,
      A.card ≤ clusterConstant s sp*B.card ∧
      ∀L∈B,s*(opposite S v (form L)).card ≤ S.card := by
  obtain ⟨L,_,many⟩ := dense_cluster s sp A (side (S:=S)) lines (by simpa using points) (traces S A)
  obtain ⟨v,valid⟩ := strictify S (form L)
  let B := A.filter (close (side (S:=S)) s L)
  refine ⟨v,fun p hp => (valid p hp).1,B,filter_subset ..,many,?_⟩
  intro M mb
  have limit := (mem_filter.mp mb).2
  change s*(differing (side (S:=S)) L M).card ≤ Fintype.card S at limit
  have sub : opposite S v (form M) ⊆ (differing (side (S:=S)) L M).image Subtype.val := by
    intro p hp
    obtain ⟨ps,neg⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨⟨p,ps⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have e := (valid p ps).2
    rcases mul_neg_iff.mp neg with h|h
    · have a := e.mp h.1
      simp [side,a,not_le.mpr h.2]
    · have a : ¬0≤ev p (form L) := fun al => (not_lt_of_ge h.1.le) (e.mpr al)
      simp [side,a,h.2.le]
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)).trans (by simpa using limit)

end Erdos101SideGeometry

/- Rich lines with similar signs determine many nondegenerate projective frames. -/

noncomputable section
namespace Erdos101SideTriangles

open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideGeometry Erdos101SidePacking
open SimpleGraph Finset
open scoped Classical

def onLine (S : Finset ℝ²) (L : Line) : Finset S := univ.filter (fun p => p.val∈L)

@[simp] theorem mem_on {S : Finset ℝ²} {p : S} {L : Line} : p∈onLine S L ↔ p.val∈L := by simp [onLine]

theorem on_card (S : Finset ℝ²) (L : Line) : (onLine S L).card=mult S L := by
  have eq : (onLine S L).image Subtype.val = incident S L := by
    ext p
    constructor
    · intro hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨q.property,mem_on.mp hq⟩
    · intro hp; obtain ⟨ps,pl⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨⟨p,ps⟩,mem_on.mpr pl,rfl⟩
  rw [←card_image_of_injective _ Subtype.val_injective,eq]; rfl

def graph (S : Finset ℝ²) (B : Finset Line) : SimpleGraph S where
  Adj a b := a≠b ∧ line[ℝ,a.val,b.val]∈B
  symm := ⟨fun a b h => ⟨h.1.symm,by rw [show ({b.val,a.val} : Set ℝ²)={a.val,b.val} from Set.pair_comm ..]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

def flat (S : Finset ℝ²) (B : Finset Line) := B.biUnion (fun L => (onLine S L).powersetCard 3)

def frames (S : Finset ℝ²) (B : Finset Line) := (graph S B).cliqueFinset 3 \ flat S B

private theorem same_line {S : Finset ℝ²} {L M : Line} (lp : L∈determined S) (mp : M∈determined S)
    {a b : S} (al : a∈onLine S L) (bl : b∈onLine S L) (am : a∈onLine S M) (bm : b∈onLine S M)
    (ne : a≠b) : L=M := by
  have n : a.val≠b.val := fun h => ne (Subtype.ext h)
  exact (unique_line lp (mem_on.mp al) (mem_on.mp bl) n).symm.trans
    (unique_line mp (mem_on.mp am) (mem_on.mp bm) n)

private theorem far {S : Finset ℝ²} {B : Finset Line} (proper : B⊆determined S)
    (rich : ∀L∈B,mult S L=4) {δ : ℝ} (dense : δ*(S.card:ℝ)^2 ≤ B.card) :
    (graph S B).FarFromTriangleFree δ := by
  have pick (L : Line) (hl : L∈B) : ∃T⊆onLine S L,T.card=3 :=
    exists_subset_card_eq (by rw [on_card,rich L hl]; decide)
  choose T sub size using pick
  let t (L : Line) := if h : L∈B then T L h else ∅
  have fits {L : Line} (h : L∈B) : t L⊆onLine S L := by simpa [t,h] using sub L h
  have num {L : Line} (h : L∈B) : (t L).card=3 := by simpa [t,h] using size L h
  have inj : Set.InjOn t (B : Set Line) := by
    intro L hl M hm eq
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<(t L).card by rw [num hl]; decide)
    exact same_line (proper hl) (proper hm) (fits hl ha) (fits hl hb)
      (fits hm (eq ▸ ha)) (fits hm (eq ▸ hb)) ne
  apply farFromTriangleFree_of_disjoint_triangles (B.image t)
  · intro U hU; obtain ⟨L,hl,rfl⟩ := mem_image.mp hU
    refine mem_cliqueFinset_iff.mpr ⟨?_,num hl⟩
    intro a ha b hb ne
    exact ⟨ne,(unique_line (proper hl) (mem_on.mp (fits hl ha)) (mem_on.mp (fits hl hb))
      (fun e => ne (Subtype.ext e))) ▸ hl⟩
  · intro U hu V hv ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hu
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hv
    intro a ha b hb
    by_contra ab
    exact ne (congrArg t (same_line (proper hL) (proper hM)
      (fits hL ha.1) (fits hL hb.1) (fits hM ha.2) (fits hM hb.2) ab))
  · rw [card_image_of_injOn inj]; simpa using dense

theorem frame_count {S : Finset ℝ²} {B : Finset Line} (proper : B⊆determined S)
    (rich : ∀L∈B,mult S L=4) {δ : ℝ} (dense : δ*(S.card:ℝ)^2 ≤ B.card) :
    triangleRemovalBound δ*(S.card:ℝ)^3 ≤ (frames S B).card+4*(B.card:ℝ) := by
  have mass := (far proper rich dense).le_card_cliqueFinset
  have exc : (flat S B).card ≤ 4*B.card := by
    apply (card_biUnion_le ..).trans
    calc _ = ∑ _L∈B, 4 := sum_congr rfl (fun L hL => by rw [card_powersetCard,on_card,rich L hL]; decide)
         _ ≤ 4*B.card := by simp [Nat.mul_comm]
  have parts := card_sdiff_add_card_inter ((graph S B).cliqueFinset 3) (flat S B)
  have smaller : ((graph S B).cliqueFinset 3 ∩ flat S B).card ≤ 4*B.card :=
    (card_le_card inter_subset_right).trans exc
  have le : ((graph S B).cliqueFinset 3).card ≤ (frames S B).card+4*B.card := by
    unfold frames; omega
  exact (by simpa using mass : triangleRemovalBound δ*(S.card:ℝ)^3 ≤ ((graph S B).cliqueFinset 3).card).trans
    (by exact_mod_cast le)

def sides (a b c : ℝ²) : Fin 3 → Line := ![line[ℝ,b,c],line[ℝ,a,c],line[ℝ,a,b]]

/-- All three genuine sides are rich, and the evaluation of each side
at its opposite vertex is nonzero. -/
theorem frame_points {S : Finset ℝ²} {B : Finset Line} {T : Finset S} (ht : T∈frames S B) :
    ∃a b c : S, T={a,b,c} ∧ (∀i,sides a.val b.val c.val i∈B) ∧
      a.val∉line[ℝ,b.val,c.val] ∧ b.val∉line[ℝ,a.val,c.val] ∧ c.val∉line[ℝ,a.val,b.val] := by
  obtain ⟨cl,off⟩ := mem_sdiff.mp ht
  have tri := mem_cliqueFinset_iff.mp cl
  obtain ⟨a,b,c,_,_,_,eq⟩ := card_eq_three.mp tri.card_eq
  have adj := (graph S B).is3Clique_triple_iff.mp (eq ▸ tri)
  have away (L : Line) (hl : L∈B) (al : a.val∈L) (bl : b.val∈L) (cc : c.val∈L) : False := by
    apply off
    refine mem_biUnion.mpr ⟨L,hl,mem_powersetCard.mpr ⟨?_,tri.card_eq⟩⟩
    rw [eq]
    exact insert_subset (mem_on.mpr al) (insert_subset (mem_on.mpr bl) (singleton_subset_iff.mpr (mem_on.mpr cc)))
  refine ⟨a,b,c,eq,?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact adj.2.2.2
    · exact adj.2.1.2
    · exact adj.1.2
  · intro h; exact away _ adj.2.2.2 h (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
  · intro h; exact away _ adj.2.1.2 (left_mem_affineSpan_pair ..) h (right_mem_affineSpan_pair ..)
  · intro h; exact away _ adj.1.2 (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) h

end Erdos101SideTriangles

/- Affine barycentric coordinates for an actual projectivity finite on all input points. -/
noncomputable section
namespace Erdos101SideProjective
open EuclideanGeometry Erdos101Melchior Erdos101PlaneChambers Erdos101SideGeometry Erdos101SideTriangles
open Finset Filter Matrix Polynomial
open scoped Classical Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def lift (p : ℝ²) : Weight := ![1,p 0,p 1]
def column (M : Mat) (p : ℝ²) := M *ᵥ lift p

theorem column_apply (M : Mat) (p : ℝ²) (i : Fin 3) : column M p i=ev p (M i) := by
  simp [column,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift,ev_apply,mul_comm]

def denominator (M : Mat) (p : ℝ²) := ∑ i,column M p i

def bary (M : Mat) (p : ℝ²) (i : Fin 3) := column M p i / denominator M p

def outside (S : Finset ℝ²) (M : Mat) := S.filter (fun p => ¬∀i,0<bary M p i)

def vertices (a b c : ℝ²) : Fin 3 → ℝ² := ![a,b,c]

def raw (a b c : ℝ²) : Mat := fun i => form (sides a b c i)

private theorem diagonal_at {S : Finset ℝ²} {a b c : ℝ²}
    (lines : ∀i,sides a b c i∈determined S) (ha : a∉line[ℝ,b,c])
    (hb : b∉line[ℝ,a,c]) (hc : c∉line[ℝ,a,b]) :
    ∀i j, column (raw a b c) (vertices a b c j) i≠0 ↔ i=j := by
  intro i j; rw [column_apply]; change ¬ev _ (form (sides a b c i))=0 ↔ i=j
  rw [zero_iff (lines i)]
  fin_cases i <;> fin_cases j <;> simp [vertices,sides,ha,hb,hc,left_mem_affineSpan_pair,right_mem_affineSpan_pair]

private theorem nonsingular {M : Mat} {u : Fin 3 → ℝ²}
    (diag : ∀i j, column M (u j) i≠0 ↔ i=j) : M.det≠0 := by
  let V : Mat := fun k j => lift (u j) k
  let d (i : Fin 3) := column M (u i) i
  have identity : M*V=Matrix.diagonal d := by
    ext i j
    change column M (u j) i = Matrix.diagonal d i j
    by_cases same : i=j
    · subst j; simp [d]
    · rw [Matrix.diagonal_apply_ne _ same]; exact not_ne_iff.mp (fun h => same ((diag i j).mp h))
  have product : (M*V).det≠0 := by
    rw [identity,Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => (diag i i).mpr rfl)
  rw [Matrix.det_mul] at product; exact left_ne_zero_of_mul product

def rescale (w : Weight) (M : Mat) := Matrix.diagonal w*M

@[simp] private theorem scale_column (w : Weight) (M : Mat) (p : ℝ²) (i : Fin 3) :
    column (rescale w M) p i = w i*column M p i := by
  simp [column,rescale,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal]

private theorem positive_weights (M : Mat) (unit : M.det≠0) (S : Finset ℝ²) :
    ∃w : Weight, (∀i,0<w i) ∧ ∀p∈S,denominator (rescale w M) p≠0 := by
  let P (p : ℝ²) : ℝ[X] := C (column M p 0)+C (column M p 1)*X+C (column M p 2)*X^2
  have evalP (p : ℝ²) (t : ℝ) : (P p).eval t = column M p 0+column M p 1*t+column M p 2*t^2 := by simp [P]
  have nonzero (p : ℝ²) : P p≠0 := by
    intro bad
    have at' (t : ℝ) : column M p 0+column M p 1*t+column M p 2*t^2=0 := by rw [←evalP,bad]; simp
    have z:=at' 0; have y:=at' 1; have x:=at' (-1)
    have zeros : M *ᵥ lift p=0 := by
      norm_num at z y x
      change column M p=0; funext i; fin_cases i
      · exact z
      · change column M p 1=0; linarith
      · change column M p 2=0; linarith
    have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr unit))
    have lift_zero : lift p=0 := inj (zeros.trans (Matrix.mulVec_zero M).symm)
    have one := congrFun lift_zero 0; norm_num [lift] at one
  have avoid : ∀ᶠ t : ℝ in atTop, ∀p∈S, ¬(P p).IsRoot t := by
    rw [Filter.eventually_all_finset]; intro p _
    apply Filter.Eventually.filter_mono Filter.atTop_le_cofinite
    rw [Filter.eventually_cofinite]; simpa only [not_not] using Polynomial.finite_setOfPred_isRoot (nonzero p)
  obtain ⟨t,tp,good⟩ := ((Filter.eventually_gt_atTop (0:ℝ)).and avoid).exists
  refine ⟨![1,t,t^2],?_,?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · intro p hp; have h := good p hp; rw [Polynomial.IsRoot,evalP] at h
    simpa [denominator,Fin.sum_univ_three,mul_comm] using h

private theorem inside_of_agreement {M : Mat} {p : ℝ²} {u : ℝ}
    (same : ∀i, 0<u*column M p i) : ∀i,0<bary M p i := by
  have sumpos : 0<u*denominator M p := by
    simpa [denominator,Fin.sum_univ_three,mul_add] using add_pos (add_pos (same 0) (same 1)) (same 2)
  intro i
  have h := div_pos (same i) sumpos
  simpa [bary,mul_div_mul_left _ _ (left_ne_zero_of_mul (same i).ne')] using h

/-- The projective map is represented by an invertible real matrix. Its
normalized coordinates sum to one wherever the affine chart is finite. -/
theorem bary_sum {M : Mat} {p : ℝ²} (finite : denominator M p≠0) : ∑ i,bary M p i=1 := by
  simp only [bary,←Finset.sum_div]; exact div_self finite

private theorem corner_image {M : Mat} {u : Fin 3 → ℝ²}
    (diag : ∀i j,column M (u j) i≠0 ↔ i=j) (i j : Fin 3) :
    bary M (u j) i=if i=j then 1 else 0 := by
  have other (k : Fin 3) (ne : k≠j) : column M (u j) k=0 := not_ne_iff.mp (fun h => ne ((diag k j).mp h))
  have d : denominator M (u j)=column M (u j) j := Finset.sum_eq_single j (fun k _ ne => other k ne) (by simp)
  by_cases eq : i=j
  · subst i; simp [bary,d,(diag j j).mpr rfl]
  · simp [bary,eq,other i eq]

/-- Every frame built from three clustered four-point lines can be made
into the coordinate triangle. A common homogeneous sign gives strict
interiority. All original points stay finite, including the exceptions. -/
theorem realize {S : Finset ℝ²} {a b c : ℝ²} (v : Weight)
    (lines : ∀i,sides a b c i∈determined S) (ha : a∉line[ℝ,b,c])
    (hb : b∉line[ℝ,a,c]) (hc : c∉line[ℝ,a,b]) :
    ∃M : Mat, M.det≠0 ∧ (∀p∈S,denominator M p≠0) ∧
      (∀i j,bary M (vertices a b c j) i=if i=j then 1 else 0) ∧
      ∀p∈S,(∀i, 0<ev p v*ev p (form (sides a b c i))) → ∀i,0<bary M p i := by
  let R := raw a b c
  have diag := diagonal_at lines ha hb hc
  have u := nonsingular diag
  obtain ⟨w,pos,finite⟩ := positive_weights R u S
  have diag' (i j) : column (rescale w R) (vertices a b c j) i≠0 ↔ i=j := by
    rw [scale_column,mul_ne_zero_iff]; exact (and_iff_right (pos i).ne').trans (diag i j)
  refine ⟨rescale w R,nonsingular diag',finite,corner_image diag',?_⟩
  intro p _ ok; apply inside_of_agreement (u:=ev p v); intro i
  rw [scale_column,column_apply,mul_left_comm]; exact mul_pos (pos i) (ok i)

end Erdos101SideProjective

/- Unrestricted quantitative extraction of projective triangles with four-point sides. -/
noncomputable section
namespace Erdos101SideReduction
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideGeometry
open Erdos101SidePacking Erdos101SideTriangles Erdos101SideProjective Finset SimpleGraph
open scoped Classical

def four (S : Finset ℝ²) := (determined S).filter (fun L => mult S L=4)
def pencil (A : Finset Line) (p : ℝ²) := A.filter (fun L => p∈L)

theorem four_card (S : Finset ℝ²) : (four S).card=(linesWithPointsFor 4 (S : Set ℝ²)).ncard := count_eq S 4

private theorem prune (S : Finset ℝ²) (A : Finset Line) {h : ℝ} (hn : 0≤h) :
    ∃D⊆A, (A.card:ℝ) ≤ D.card+S.card*h ∧ ∀L∈D,∀p∈S,p∈L → h≤(pencil A p).card := by
  let low (p : ℝ²) := if (pencil A p).card<h then pencil A p else ∅
  let bad := S.biUnion low
  have each (p : ℝ²) : ((low p).card:ℝ) ≤ h := by
    by_cases small : (pencil A p).card<h
    · simpa [low,small] using small.le
    · simpa [low,small] using hn
  have bound : (bad.card:ℝ) ≤ (S.card:ℝ)*h := by
    have hc : bad.card ≤ ∑ p∈S, (low p).card := card_biUnion_le
    calc (bad.card:ℝ) ≤ ∑ p∈S, ((low p).card:ℝ) := by exact_mod_cast hc
         _ ≤ ∑ _p∈S,h := sum_le_sum (fun p _ => each p)
         _ = _ := by simp
  refine ⟨A\bad,sdiff_subset,?_,?_⟩
  · have split : (A.card:ℝ) ≤ (A\bad).card+(bad.card:ℝ) := by exact_mod_cast (card_le_card_sdiff_add_card (s:=A) (t:=bad))
    linarith
  · intro L hl p hp pl; by_contra! small
    exact (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨p,hp,by rw [show low p=pencil A p from if_pos small]; exact mem_filter.mpr ⟨(mem_sdiff.mp hl).1,pl⟩⟩)

private theorem outside_le {S : Finset ℝ²} {M : Mat} {v : Weight} {L : Fin 3 → Line} {q : ℕ}
    (vz : ∀p∈S,ev p v≠0) (proper : ∀i,L i∈determined S) (rich : ∀i,mult S (L i)=4)
    (side : ∀i,q*(opposite S v (form (L i))).card ≤ S.card)
    (inside : ∀p∈S,(∀i,0<ev p v*ev p (form (L i))) → ∀i,0<bary M p i) :
    q*(outside S M).card ≤ 3*S.card+12*q := by
  let err (i : Fin 3) := opposite S v (form (L i)) ∪ incident S (L i)
  have sub : outside S M ⊆ univ.biUnion err := by
    intro p hp; obtain ⟨ps,fail⟩ := mem_filter.mp hp
    by_contra miss
    apply fail (inside p ps ?_)
    intro i
    have clean : p∉err i := fun h => miss (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    have pos : ¬ev p v*ev p (form (L i))<0 := fun h => clean (mem_union_left _ (mem_filter.mpr ⟨ps,h⟩))
    have nz : ev p (form (L i))≠0 := fun h => clean (mem_union_right _ (mem_filter.mpr ⟨ps,(zero_iff (proper i) p).mp h⟩))
    exact lt_of_le_of_ne (le_of_not_gt pos) (mul_ne_zero (vz p ps) nz).symm
  have each (i : Fin 3) : q*(err i).card ≤ S.card+4*q := by
    have hc : (err i).card ≤ (opposite S v (form (L i))).card+4 := (card_union_le ..).trans_eq (congrArg _ (rich i))
    have le := Nat.mul_le_mul_left q hc
    rw [Nat.mul_add] at le; have hs:=side i; omega
  have size := Nat.mul_le_mul_left q ((card_le_card sub).trans (card_biUnion_le (s:=univ) (t:=err)))
  rw [Fin.sum_univ_three,Nat.mul_add,Nat.mul_add] at size
  have a:=each 0; have b:=each 1; have c:=each 2; omega

/-- The points are ordered only to specify the matrix. The counted objects
are unordered triples from the original point set. -/
def Good (S : Finset ℝ²) (δ : ℝ) (s : ℕ) (T : Finset S) : Prop :=
  ∃a b c : S, T={a,b,c} ∧ (∀i,mult S (sides a.val b.val c.val i)=4) ∧
    (∀i, δ*S.card/2 ≤ (pencil (four S) (vertices a.val b.val c.val i)).card) ∧
    ∃M : Mat, M.det≠0 ∧ (∀p∈S,denominator M p≠0) ∧
      (∀i j,bary M (vertices a.val b.val c.val j) i=if i=j then 1 else 0) ∧
      s*(outside S M).card ≤ S.card

private theorem family_bound (S : Finset ℝ²) {B : Finset Line} (proper : B⊆determined S) : B.card ≤ S.card^2 := by
  calc B.card ≤ (determined S).card := card_le_card proper
       _ ≤ S.offDiag.card := card_image_le
       _ ≤ S.card^2 := by rw [offDiag_card,pow_two]; exact Nat.sub_le ..

/-- For every density and tolerance, a positive proportion of all vertex
triples give triangles with rich sides, three high-degree corners, and
at most the prescribed fraction of points outside the strict interior. -/
theorem dense_triangles (δ : ℝ) (dp : 0<δ) (s : ℕ) (sp : 0 < s) :
    ∃η : ℝ, 0<η ∧ ∃N : ℕ, ∀S : Finset ℝ², N≤S.card →
      δ*(S.card:ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃F : Finset (Finset S), η*(S.card:ℝ)^3 ≤ F.card ∧ ∀T∈F,Good S δ s T := by
  let q := 6*s
  have qp : 0 < q := by dsimp [q]; omega
  let C := clusterConstant q qp
  have cp : 0<C := by dsimp [C,clusterConstant]; omega
  let d := δ/(2*(C:ℝ))
  have dp' : 0<d := by dsimp [d]; positivity
  let t := triangleRemovalBound d
  have tp : 0<t := triangleRemovalBound_pos dp'
  obtain ⟨N,hN⟩ := exists_nat_ge (8/t)
  refine ⟨t/2,by positivity,max N (24*s),?_⟩
  intro S hsize hm
  have large := (max_le_iff.mp hsize).2
  have npos : 0<S.card := by omega
  have nreal : (0:ℝ)<S.card := by exact_mod_cast npos
  rw [←four_card] at hm
  obtain ⟨D,df,pruned,degree⟩ := prune S (four S) (h:=δ*S.card/2) (by positivity)
  have denseD : δ*(S.card:ℝ)^2/2 ≤ D.card := by nlinarith only [hm,pruned]
  have posD : (0:ℝ)<D.card := lt_of_lt_of_le (by positivity) denseD
  have dn : D.Nonempty := card_pos.mp (by exact_mod_cast posD)
  obtain ⟨v,vz,B,bd,big,shallow⟩ := common_chart q qp S D npos dn
  have proper : B⊆determined S := (bd.trans df).trans (filter_subset ..)
  have rich (L : Line) (hl : L∈B) := (mem_filter.mp (df (bd hl))).2
  have dB : d*(S.card:ℝ)^2 ≤ B.card := by
    have realbig : (D.card:ℝ) ≤ (C:ℝ)*(B.card:ℝ) := by exact_mod_cast big
    dsimp [d]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<2*(C:ℝ))]; nlinarith only [denseD,realbig]
  refine ⟨frames S B,?_,?_⟩
  · have mass := frame_count proper rich dB
    have gap : 8/t ≤ S.card := hN.trans (by exact_mod_cast (max_le_iff.mp hsize).1)
    have nlarge := (div_le_iff₀ tp).mp gap
    have loss : (B.card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast family_bound S proper
    have scaled := mul_le_mul_of_nonneg_right nlarge (sq_nonneg (S.card:ℝ))
    change t*(S.card:ℝ)^3 ≤ _ at mass
    nlinarith only [mass,scaled,loss]
  · intro T ht; obtain ⟨a,b,c,eq,lines,ha,hb,hc⟩ := frame_points ht
    let L := sides a.val b.val c.val
    have valid (i) : L i∈determined S := proper (lines i)
    have full (i) : mult S (L i)=4 := rich _ (lines i)
    obtain ⟨M,unit,finite,corner,inside⟩ := realize v valid ha hb hc
    have misses := outside_le (q:=q) vz valid full (fun i => shallow _ (lines i)) inside
    refine ⟨a,b,c,eq,full,?_,M,unit,finite,corner,?_⟩
    · intro i; fin_cases i
      · exact degree _ (bd (lines 2)) _ a.property (left_mem_affineSpan_pair ..)
      · exact degree _ (bd (lines 0)) _ b.property (left_mem_affineSpan_pair ..)
      · exact degree _ (bd (lines 0)) _ c.property (right_mem_affineSpan_pair ..)
    · dsimp [q] at misses; nlinarith only [misses,large]

end Erdos101SideReduction

/- Incidence preservation in the finite affine chart, in plane coordinates. -/
noncomputable section
namespace Erdos101SideMap
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideProjective
open Matrix Finset
open scoped Classical Matrix

def point (M : Mat) (p : ℝ²) : ℝ² := !₂[bary M p 1,bary M p 2]
def interior (p : ℝ²) := 0<p 0 ∧ 0<p 1 ∧ p 0+p 1<1

theorem interior_iff {M : Mat} {p : ℝ²} (hp : denominator M p≠0) :
    interior (point M p) ↔ ∀i,0<bary M p i := by
  have sum := bary_sum hp; rw [Fin.sum_univ_three] at sum
  change (0<bary M p 1 ∧ 0<bary M p 2 ∧ bary M p 1+bary M p 2<1) ↔ _
  constructor
  · rintro ⟨x,y,xy⟩ i; fin_cases i
    · change 0<bary M p 0; linarith
    · exact x
    · exact y
  · intro h; exact ⟨h 1,h 2,by linarith [h 0]⟩

private def J : Mat := !![1,1,1;0,1,0;0,0,1]
private def standard (M : Mat) := J*M
private theorem standard_det (M : Mat) : (standard M).det=M.det := by
  rw [standard,Matrix.det_mul]; simp [J,Matrix.det_fin_three]

private theorem homogeneous {M : Mat} {p : ℝ²} (hp : denominator M p≠0) :
    standard M *ᵥ lift p = denominator M p • lift (point M p) := by
  rw [standard,←Matrix.mulVec_mulVec]; change J *ᵥ column M p = _
  funext i; fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,J,lift,point,bary,denominator] <;>
    field_simp [show column M p 0+column M p 1+column M p 2≠0 by simpa [denominator,Fin.sum_univ_three] using hp]

theorem inj_on {S : Finset ℝ²} {M : Mat} (hm : M.det≠0) (finite : ∀p∈S,denominator M p≠0) :
    Set.InjOn (point M) (S : Set ℝ²) := by
  intro p ps q qs eq
  have hp:=homogeneous (finite p ps); have hq:=homogeneous (finite q qs)
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (standard M)).mpr
    (isUnit_iff_ne_zero.mpr ((standard_det M).trans_ne hm)))
  have proportional : denominator M q • lift p=denominator M p • lift q := by
    apply inj; rw [Matrix.mulVec_smul,Matrix.mulVec_smul,hp,hq,eq,smul_comm]
  have deneq : denominator M q=denominator M p := by simpa [lift] using congrFun proportional 0
  rw [deneq] at proportional
  have same := (smul_right_injective _ (finite p ps)) proportional
  ext i; fin_cases i
  · exact congrFun same 1
  · exact congrFun same 2

private def columns (x : Fin 3 → ℝ²) : Mat := fun i j => lift (x j) i
private theorem det_columns (p q r : ℝ²) : (columns (vertices p q r)).det=ev r (normal p q) := by
  simp [columns,vertices,lift,Matrix.det_fin_three,ev_apply,normal]; ring

private theorem det_identity {M : Mat} {x : Fin 3 → ℝ²} (finite : ∀i,denominator M (x i)≠0) :
    M.det*(columns x).det=(columns (fun i => point M (x i))).det*∏i,denominator M (x i) := by
  have eq : standard M * columns x = columns (fun i => point M (x i)) * Matrix.diagonal (fun i => denominator M (x i)) := by
    ext i j; rw [Matrix.mul_diagonal]
    change (standard M *ᵥ lift (x j)) i = _
    rw [homogeneous (finite j)]; exact mul_comm ..
  have det := congrArg Matrix.det eq
  simpa only [Matrix.det_mul,standard_det,Matrix.det_diagonal] using det

theorem incidence {S : Finset ℝ²} {M : Mat} (hm : M.det≠0) (finite : ∀p∈S,denominator M p≠0)
    {p q r : ℝ²} (ps : p∈S) (qs : q∈S) (rs : r∈S) (pq : p≠q) :
    point M r∈line[ℝ,point M p,point M q] ↔ r∈line[ℝ,p,q] := by
  have hx (i : Fin 3) : vertices p q r i∈S := by fin_cases i <;> assumption
  have d:= det_identity (M:=M) (x:=vertices p q r) (fun i => finite _ (hx i))
  have ids : (fun i => point M (vertices p q r i))=vertices (point M p) (point M q) (point M r) := by funext i; fin_cases i <;> rfl
  rw [ids,det_columns,det_columns] at d
  have pn : point M p≠point M q := fun h => pq (inj_on hm finite ps qs h)
  rw [←on_line pn,←on_line pq]
  have prodne := Finset.prod_ne_zero_iff.mpr (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) => finite _ (hx i))
  constructor
  · intro h; rw [h,zero_mul] at d; exact (mul_eq_zero.mp d).resolve_left hm
  · intro h; rw [h,mul_zero] at d; exact (mul_eq_zero.mp d.symm).resolve_right prodne

end Erdos101SideMap

/- Transfer all point-line multiplicities, degrees and the no-five condition across the chart. -/
noncomputable section
namespace Erdos101SideTransport
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideProjective
open Erdos101SideReduction Erdos101SideMap Finset
open scoped Classical

private theorem cap_of_counts {S : Finset ℝ²} (bound : ∀L∈determined S,mult S L≤4) :
    NonCollinearFor 5 (S : Set ℝ²) := by
  intro A sub fin size col
  have five : fin.toFinset.card=5 := (Set.ncard_eq_toFinset_card A fin).symm.trans size
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<fin.toFinset.card by omega)
  have aa := fin.mem_toFinset.mp ha; have bb := fin.mem_toFinset.mp hb
  have line := mem_determined.mpr ⟨a,sub aa,b,sub bb,ne,rfl⟩
  have inside : fin.toFinset⊆incident S (line[ℝ,a,b]) := by
    intro p hp; have ap:=fin.mem_toFinset.mp hp
    exact mem_filter.mpr ⟨sub ap,col.mem_affineSpan_of_mem_of_ne aa bb ap ne⟩
  have h := card_le_card inside; have c := bound _ line; change (incident S _).card≤4 at c; omega

/-- The bijection on points induces a bijection on their determined lines. -/
theorem correspondence {S : Finset ℝ²} {M : Mat} (hm : M.det≠0) (finite : ∀p∈S,denominator M p≠0) :
    ∃f : Line → Line, Set.InjOn f (determined S : Set Line) ∧
      determined (S.image (point M))=(determined S).image f ∧
      ∀L∈determined S,mult (S.image (point M)) (f L)=mult S L ∧
        ∀p∈S,(point M p∈f L ↔ p∈L) := by
  let g := point M
  let D := determined S
  have inj := inj_on hm finite
  choose a ha b hb ne eq using (fun L (h : L∈D) => mem_determined.mp h)
  let f (L : Line) := if h : L∈D then line[ℝ,g (a L h),g (b L h)] else ⊥
  have proper (L : Line) (hl : L∈D) : f L∈determined (S.image g) := by
    rw [show f L=line[ℝ,g (a L hl),g (b L hl)] from dif_pos hl]
    exact mem_determined.mpr ⟨_,mem_image_of_mem _ (ha L hl),_,mem_image_of_mem _ (hb L hl),
      fun e => ne L hl (inj (ha L hl) (hb L hl) e),rfl⟩
  have same (L : Line) (hl : L∈D) (p : ℝ²) (ps : p∈S) : g p∈f L ↔ p∈L := by
    rw [show f L=line[ℝ,g (a L hl),g (b L hl)] from dif_pos hl]
    exact (incidence hm finite (ha L hl) (hb L hl) ps (ne L hl)).trans (Iff.of_eq (congrArg (fun K : Line => p∈K) (eq L hl)))
  refine ⟨f,?_,?_,?_⟩
  · intro L hl K hk e
    have aa : a L hl∈L := (congrArg (fun K : Line => a L hl∈K) (eq L hl)).mp (left_mem_affineSpan_pair ..)
    have bb : b L hl∈L := (congrArg (fun K : Line => b L hl∈K) (eq L hl)).mp (right_mem_affineSpan_pair ..)
    exact (eq L hl).symm.trans (unique_line hk
      ((same K hk _ (ha L hl)).mp (e ▸ (same L hl _ (ha L hl)).mpr aa))
      ((same K hk _ (hb L hl)).mp (e ▸ (same L hl _ (hb L hl)).mpr bb)) (ne L hl))
  · ext K; constructor
    · intro hk; obtain ⟨x,hx,y,hy,xy,xyK⟩ := mem_determined.mp hk
      obtain ⟨p,ps,rfl⟩ := mem_image.mp hx; obtain ⟨q,qs,rfl⟩ := mem_image.mp hy
      have pq : p≠q := fun e => xy (congrArg _ e)
      let L := line[ℝ,p,q]
      have hl : L∈D := mem_determined.mpr ⟨p,ps,q,qs,pq,rfl⟩
      refine mem_image.mpr ⟨L,hl,?_⟩
      exact (unique_line (proper L hl) ((same L hl p ps).mpr (left_mem_affineSpan_pair ..))
        ((same L hl q qs).mpr (right_mem_affineSpan_pair ..)) xy).symm.trans xyK
    · intro hk; obtain ⟨L,hl,rfl⟩ := mem_image.mp hk; exact proper L hl
  · intro L hl; refine ⟨?_,same L hl⟩
    have e : incident (S.image g) (f L)=(incident S L).image g := by
      ext x; constructor
      · intro hx; obtain ⟨xs,xl⟩ := mem_filter.mp hx; obtain ⟨p,ps,rfl⟩ := mem_image.mp xs
        exact mem_image_of_mem _ (mem_filter.mpr ⟨ps,(same L hl p ps).mp xl⟩)
      · intro hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; obtain ⟨ps,pl⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_image_of_mem _ ps,(same L hl p ps).mpr pl⟩
    rw [mult,e]; apply card_image_of_injOn; exact inj.mono (coe_subset.mpr (filter_subset ..))

/-- The genuine four-point line count and each individual four-line degree
are unchanged. The output satisfies the same five-point cap. -/
theorem invariants {S : Finset ℝ²} {M : Mat} (hm : M.det≠0) (finite : ∀p∈S,denominator M p≠0)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) : let U := S.image (point M)
    U.card=S.card ∧ NonCollinearFor 5 (U : Set ℝ²) ∧ (four U).card=(four S).card ∧
      ∀p∈S,(pencil (four U) (point M p)).card=(pencil (four S) p).card := by
  dsimp only
  obtain ⟨f,inj,image,good⟩ := correspondence hm finite
  let U := S.image (point M)
  have equal : four U=(four S).image f := by
    ext K; constructor
    · intro hk; obtain ⟨kd,mk⟩ := mem_filter.mp hk
      rw [image] at kd; obtain ⟨L,hl,rfl⟩ := mem_image.mp kd
      exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hl,((good L hl).1).symm.trans mk⟩,rfl⟩
    · intro hk; obtain ⟨L,hl,rfl⟩ := mem_image.mp hk
      obtain ⟨ld,sz⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨image ▸ mem_image_of_mem _ ld,((good L ld).1).trans sz⟩
  refine ⟨card_image_of_injOn (inj_on hm finite),cap_of_counts ?_,?_,?_⟩
  · intro K hk; rw [image] at hk; obtain ⟨L,hl,rfl⟩ := mem_image.mp hk
    obtain ⟨x,_,y,_,_,xy⟩ := mem_determined.mp hl
    rw [(good L hl).1,←xy]; exact capped cap
  · change (four U).card=_; rw [equal]; apply card_image_of_injOn; exact inj.mono (coe_subset.mpr (filter_subset ..))
  · intro p hp
    have eq : pencil (four U) (point M p)=(pencil (four S) p).image f := by
      ext K; constructor
      · intro hk; obtain ⟨kf,pk⟩ := mem_filter.mp hk; rw [equal] at kf; obtain ⟨L,hl,rfl⟩ := mem_image.mp kf
        exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hl,((good L (mem_filter.mp hl).1).2 p hp).mp pk⟩,rfl⟩
      · intro hk; obtain ⟨L,hl,rfl⟩ := mem_image.mp hk; obtain ⟨lf,pl⟩ := mem_filter.mp hl
        exact mem_filter.mpr ⟨equal ▸ mem_image_of_mem _ lf,((good L (mem_filter.mp lf).1).2 p hp).mpr pl⟩
    change (pencil (four U) (point M p)).card=_
    rw [eq]; apply card_image_of_injOn; exact inj.mono (coe_subset.mpr ((filter_subset ..).trans (filter_subset ..)))

end Erdos101SideTransport

/- Degree losses under restriction and a positive minimum-degree core. -/
noncomputable section
namespace Erdos101SideCore
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideReduction Finset
open scoped Classical

private theorem survives {T S : Finset ℝ²} (sub : T⊆S) {L : Line} (hl : L∈four S)
    (keep : ∀x∈S,x∈L → x∈T) : L∈four T := by
  obtain ⟨proper,rich⟩ := mem_filter.mp hl
  have e : incident T L=incident S L := by
    apply Subset.antisymm (filter_subset_filter _ sub)
    intro x hx; obtain ⟨xs,xl⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨keep x xs xl,xl⟩
  have h : (incident T L).card=4 := (congrArg card e).trans rich
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<(incident T L).card by omega)
  obtain ⟨at',al⟩ := mem_filter.mp ha; obtain ⟨bt,bl⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_determined.mpr ⟨a,at',b,bt,ab,unique_line proper al bl ab⟩,h⟩

private theorem missed {T S : Finset ℝ²} (sub : T⊆S) {L : Line} (hl : L∈four S) (lost : L∉four T) :
    ∃x∈S\T,x∈L := by
  by_contra! none
  exact lost (survives sub hl (fun x xs xl => by by_contra xt; exact none x (mem_sdiff.mpr ⟨xs,xt⟩) xl))

private theorem pencil_le (S : Finset ℝ²) {p : ℝ²} (hp : p∈S) :
    (Erdos101SideReduction.pencil (four S) p).card ≤ S.card := by
  have sub : Erdos101SideReduction.pencil (four S) p ⊆ (determined S).filter (fun L => p∈L) :=
    filter_subset_filter _ (filter_subset ..)
  rw [←full_pencil hp] at sub
  exact (card_le_card sub).trans (card_image_le.trans (card_le_card (erase_subset ..)))

/-- One deleted point can spoil at most one four-point line through any
specified surviving point. -/
theorem local_loss {T S : Finset ℝ²} (sub : T⊆S) {p : ℝ²} (hp : p∈T) :
    (Erdos101SideReduction.pencil (four S) p).card ≤ (Erdos101SideReduction.pencil (four T) p).card+(S\T).card := by
  let A := Erdos101SideReduction.pencil (four S) p
  let B := Erdos101SideReduction.pencil (four T) p
  have cover : A\B ⊆ (S\T).image (fun x => line[ℝ,p,x]) := by
    intro L hl; obtain ⟨inA,out⟩ := mem_sdiff.mp hl; obtain ⟨ls,pl⟩ := mem_filter.mp inA
    have lt' : L∉four T := fun lt => out (mem_filter.mpr ⟨lt,pl⟩)
    obtain ⟨x,xr,xl⟩ := missed sub ls lt'
    have px : p≠x := fun e => (mem_sdiff.mp xr).2 (e ▸ hp)
    exact mem_image.mpr ⟨x,xr,unique_line (mem_filter.mp ls).1 pl xl px⟩
  have h := (card_le_card cover).trans card_image_le
  have part := card_le_card_sdiff_add_card (s:=A) (t:=B)
  change A.card ≤ B.card+_; omega

theorem total_loss {T S : Finset ℝ²} (sub : T⊆S) :
    (four S).card ≤ (four T).card+(S\T).card*S.card := by
  let E := S\T
  have cover : four S\four T ⊆ E.biUnion (Erdos101SideReduction.pencil (four S)) := by
    intro L hl; obtain ⟨ls,lt'⟩:=mem_sdiff.mp hl; obtain ⟨x,xr,xl⟩:=missed sub ls lt'
    exact mem_biUnion.mpr ⟨x,xr,mem_filter.mpr ⟨ls,xl⟩⟩
  have limit : (four S\four T).card ≤ E.card*S.card := by
    calc _ ≤ _ := (card_le_card cover).trans card_biUnion_le
         _ ≤ ∑ _p∈E,S.card := sum_le_sum (fun p hp => pencil_le S (mem_sdiff.mp hp).1)
         _ = _ := by simp
  have part := card_le_card_sdiff_add_card (s:=four S) (t:=four T); dsimp only [E] at limit; omega

/-- Maximizing the number of four-point lines minus a linear penalty
produces a subset on which each individual point has the required degree. -/
theorem core (S : Finset ℝ²) (h : ℝ) (hn : 0≤h) : ∃U⊆S,
    (four S).card ≤ (four U).card+h*S.card ∧ ∀p∈U,h≤(Erdos101SideReduction.pencil (four U) p).card := by
  let score (U : Finset ℝ²) := ((four U).card:ℝ)-h*U.card
  obtain ⟨U,hu,best⟩ := S.powerset.exists_max_image score ⟨S,mem_powerset.mpr (Subset.refl _)⟩
  have us := mem_powerset.mp hu
  refine ⟨U,us,?_,?_⟩
  · have a := best S (mem_powerset.mpr (Subset.refl _)); dsimp [score] at a
    have nonneg : 0≤h*(U.card:ℝ) := mul_nonneg hn (Nat.cast_nonneg _); linarith
  · intro p hp; let T := U.erase p
    have part : (four U).card ≤ (four T).card+(Erdos101SideReduction.pencil (four U) p).card := by
      have inc : (four U).filter (fun L => p∉L)⊆four T := by
        intro L hl; obtain ⟨good,off⟩ := mem_filter.mp hl
        exact survives (erase_subset ..) good (fun x xu xl => mem_erase.mpr ⟨fun e => off (e ▸ xl),xu⟩)
      have split := card_filter_add_card_filter_not (s:=four U) (fun L => p∈L)
      have le := card_le_card inc; change _ ≤ _+((four U).filter _).card; omega
    have opt := best T (mem_powerset.mpr ((erase_subset ..).trans us)); dsimp only [score] at opt
    have sz : (T.card:ℝ)+1=U.card := by exact_mod_cast card_erase_add_one hp
    have hreal : ((four U).card:ℝ) ≤ (four T).card+((Erdos101SideReduction.pencil (four U) p).card:ℝ) := by exact_mod_cast part
    nlinarith only [hreal,opt,congrArg (fun z : ℝ => h*z) sz]

theorem four_le_square (S : Finset ℝ²) : (four S).card ≤ S.card^2 := by
  calc _ ≤ (determined S).card := card_le_card (filter_subset ..)
       _ ≤ S.offDiag.card := card_image_le
       _ ≤ _ := by rw [offDiag_card,pow_two]; exact Nat.sub_le ..

theorem degree_sum (S : Finset ℝ²) : (∑p∈S,(Erdos101SideReduction.pencil (four S) p).card)=4*(four S).card := by
  calc _ = ∑L∈four S,mult S L := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p∈L)
       _ = ∑ _L∈four S,4 := sum_congr rfl (fun L hl => (mem_filter.mp hl).2)
       _ = _ := by simp [Nat.mul_comm]

end Erdos101SideCore

/- A minimum-degree reduction inside a fixed ordinary Euclidean triangle. -/
noncomputable section
namespace Erdos101TriangleCore
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideProjective
open Erdos101SideMap Erdos101SideTransport Erdos101SideReduction Erdos101SideCore Finset Filter Asymptotics
open scoped Classical Topology

def corner (i : Fin 3) : ℝ² := !₂[if (1:Fin 3)=i then 1 else 0,if (2:Fin 3)=i then 1 else 0]

def triangular (Q : Finset ℝ²) := (∀i,corner i∈Q) ∧ ∀p∈Q, (∃i,p=corner i) ∨ interior p

def degree (S : Finset ℝ²) (p : ℝ²) := (Erdos101SideReduction.pencil (four S) p).card

/-- An arbitrary dense configuration with no five collinear gives a
configuration with precisely three hull vertices. It retains quadratic
four-line count and linear degree at every point, including all corners.
All three lower bounds are measured against the original size. -/
theorem triangle_core (δ : ℝ) (dp : 0<δ) : ∃N : ℕ, ∀S : Finset ℝ², N≤S.card →
    NonCollinearFor 5 (S : Set ℝ²) → δ*(S.card:ℝ)^2≤(linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃Q : Finset ℝ², triangular Q ∧ NonCollinearFor 5 (Q : Set ℝ²) ∧ Q.card≤S.card ∧
      δ*S.card/4≤Q.card ∧ δ*(S.card:ℝ)^2/4≤(linesWithPointsFor 4 (Q : Set ℝ²)).ncard ∧
      ∀p∈Q, δ*S.card/4≤degree Q p := by
  obtain ⟨k,hk⟩:=exists_nat_ge (4/δ)
  let s := max 2 k
  have two : 2 ≤ s := le_max_left ..
  have qs : 4 ≤ δ*(s:ℝ) := by
    have h : 4/δ≤(s:ℝ) := hk.trans (by exact_mod_cast (le_max_right 2 k))
    simpa [mul_comm] using (div_le_iff₀ dp).mp h
  obtain ⟨η,ep,K,frames⟩:=dense_triangles (δ/2) (by positivity) s (by omega)
  obtain ⟨N,hN⟩:=exists_nat_ge (2*(K:ℝ)/δ)
  refine ⟨max 1 N,?_⟩
  intro S big cap dense; rw [←four_card] at dense
  have sn : 0<S.card := (le_max_left ..).trans big
  have sn' : (0:ℝ)<S.card := by exact_mod_cast sn
  obtain ⟨U,us,save,mind⟩:=core S (δ*S.card/2) (by positivity)
  have us' : (U.card:ℝ)≤S.card := by exact_mod_cast card_le_card us
  have pop : δ*(S.card:ℝ)^2/2≤(four U).card := by nlinarith only [save,dense]
  have ub : ((four U).card:ℝ)≤(S.card:ℝ)*U.card := by
    calc _ ≤ (U.card:ℝ)^2 := by exact_mod_cast four_le_square U
         _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right us' (Nat.cast_nonneg _)
  have usize : δ*S.card/2≤U.card := by
    apply (mul_le_mul_iff_of_pos_right sn').mp; nlinarith only [pop,ub]
  have enough : K≤U.card := by
    have h : 2*(K:ℝ)/δ≤S.card := hN.trans (by exact_mod_cast (le_max_right ..).trans big)
    have hh := (div_le_iff₀ dp).mp h; exact_mod_cast (by linarith : (K:ℝ)≤U.card)
  have up : (0:ℝ)<U.card := lt_of_lt_of_le (by positivity) usize
  have du : (δ/2)*(U.card:ℝ)^2≤(linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    rw [←four_card]
    calc _ ≤ (δ/2)*(S.card:ℝ)^2 := by gcongr
         _ ≤ _ := by linarith only [pop]
  obtain ⟨F,fc,tri⟩:=frames U enough du
  have fpos : (0:ℝ)<F.card := lt_of_lt_of_le (by positivity) fc
  obtain ⟨t,ht⟩:=card_pos.mp (show 0<F.card by exact_mod_cast fpos)
  obtain ⟨a,b,c,_,_,_,M,hm,finite,images,out⟩:=tri t ht
  let u := vertices a.val b.val c.val
  have support (i : Fin 3) : u i∈U := by fin_cases i <;> exact Subtype.property _
  have corners (i : Fin 3) : point M (u i)=corner i := by
    ext j; fin_cases j <;> simp [point,corner,u,images]
  let T := (U\outside U M) ∪ univ.image u
  have tu : T⊆U := union_subset sdiff_subset (image_subset_iff.mpr (fun i _ => support i))
  have keep (i : Fin 3) : u i∈T := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have drop : U\T ⊆ outside U M := by
    intro p hp; by_contra miss; exact (mem_sdiff.mp hp).2 (mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,miss⟩))
  have limit : s*(U\T).card≤U.card := (Nat.mul_le_mul_left _ (card_le_card drop)).trans out
  have lim : (s:ℝ)*((U\T).card:ℝ)≤U.card := by exact_mod_cast limit
  have er : (0:ℝ)≤(U\T).card := Nat.cast_nonneg _
  have loss : ((U\T).card:ℝ)≤δ*S.card/4 := by
    have lo := mul_le_mul_of_nonneg_right qs er
    have hi := mul_le_mul_of_nonneg_left (lim.trans us') dp.le
    nlinarith only [lo,hi]
  have sz : δ*S.card/4≤T.card := by
    have l := (Nat.mul_le_mul_right ((U\T).card) two).trans limit
    have split := card_sdiff_add_card_eq_card tu
    have l' : 2*((U\T).card:ℝ) ≤ U.card := by exact_mod_cast l
    have split' : ((U\T).card:ℝ)+(T.card:ℝ)=U.card := by exact_mod_cast split
    linarith
  have finiteT (p) (hp : p∈T) := finite p (tu hp)
  have capT := NonCollinearFor.subset (coe_subset.mpr (tu.trans us)) cap
  obtain ⟨eq,capQ,countQ,degQ⟩ := invariants hm finiteT capT
  let Q := T.image (point M)
  refine ⟨Q,⟨?_,?_⟩,capQ,eq ▸ card_le_card (tu.trans us),eq ▸ sz,?_,?_⟩
  · intro i; exact corners i ▸ mem_image_of_mem _ (keep i)
  · intro p hp; obtain ⟨x,xt,rfl⟩:=mem_image.mp hp
    rcases mem_union.mp xt with interior'|vertex
    · right; apply (interior_iff (finiteT x xt)).mpr
      by_contra fail; exact (mem_sdiff.mp interior').2 (mem_filter.mpr ⟨tu xt,fail⟩)
    · left; obtain ⟨i,_,rfl⟩:=mem_image.mp vertex; exact ⟨i,corners i⟩
  · rw [←four_card]; change δ*(S.card:ℝ)^2/4≤((four (T.image (point M))).card:ℝ); rw [countQ]
    have sum : ((four U).card:ℝ)≤(four T).card+((U\T).card:ℝ)*(U.card:ℝ) := by exact_mod_cast total_loss tu
    have prod := mul_le_mul loss us' (Nat.cast_nonneg _) (by positivity)
    nlinarith only [pop,sum,prod]
  · intro p hp; obtain ⟨x,xt,rfl⟩:=mem_image.mp hp
    unfold degree; rw [degQ x xt]
    have h : ((Erdos101SideReduction.pencil (four U) x).card:ℝ)≤(Erdos101SideReduction.pencil (four T) x).card+((U\T).card:ℝ) := by exact_mod_cast local_loss tu xt
    have old := mind x (tu xt); linarith

end Erdos101TriangleCore

/- Equivalence with the exact upstream little-o assertion. -/
noncomputable section
namespace Erdos101TriangleCore
open EuclideanGeometry Erdos101SideReduction Erdos101SideCore Finset Filter Asymptotics
open scoped Classical Topology

/-- For sets consisting of the three standard corners and points strictly
inside their triangle, the smallest four-line degree is uniformly sublinear. -/
def triangle_gap : Prop := ∀c : ℝ, 0<c → ∃N : ℕ, ∀Q : Finset ℝ², N≤Q.card →
    triangular Q → NonCollinearFor 5 (Q : Set ℝ²) → ∃p∈Q,(degree Q p:ℝ)<c*Q.card

private theorem count_le_max (Q : Finset ℝ²) (cap : NonCollinearFor 5 (Q : Set ℝ²)) :
    (four Q).card≤Erdos101.numLinesWithFourPointMax Q.card := by
  rw [four_card]; apply le_csSup
  · refine ⟨Q.card^2,?_⟩; rintro _ ⟨U,sz,finite,_,rfl⟩
    let S := finite.toFinset
    have e : (S : Set ℝ²)=U := finite.coe_toFinset
    have sc : S.card=Q.card := (Set.ncard_eq_toFinset_card U finite).symm.trans sz
    rw [←e,←four_card,←sc]; exact four_le_square S
  · exact ⟨(Q : Set ℝ²),Set.ncard_coe_finset _,Q.finite_toSet,cap,rfl⟩

/-- The original conjecture is equivalent to finding one point incident
to a sublinear number of four-point lines in this fixed triangular class. -/
theorem gap_iff : (type_of% @Erdos101.erdos_101) ↔ triangle_gap := by
  constructor
  · intro full c cp
    obtain ⟨N,hN⟩:=eventually_atTop.mp (full.bound (show 0<c/8 by positivity))
    refine ⟨max 1 N,?_⟩; intro Q big _ cap
    have qp : (0:ℝ)<Q.card := by exact_mod_cast (show 0<Q.card from (le_max_left ..).trans big)
    have upper:=hN _ ((le_max_right ..).trans big)
    change ‖(Erdos101.numLinesWithFourPointMax Q.card:ℝ)‖≤c/8*‖(Q.card:ℝ)^2‖ at upper
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at upper
    have cnt : ((four Q).card:ℝ)≤Erdos101.numLinesWithFourPointMax Q.card := by exact_mod_cast count_le_max Q cap
    by_contra! every
    have total : (Q.card:ℝ)*(c*Q.card)≤4*((four Q).card:ℝ) := by
      calc _ = ∑ _p∈Q,c*Q.card := by simp
           _ ≤ ∑ p∈Q,(degree Q p:ℝ) := sum_le_sum every
           _ = _ := by exact_mod_cast degree_sum Q
    nlinarith only [total,cnt,upper, mul_pos cp (sq_pos_of_pos qp)]
  · intro sparse
    apply IsLittleO.of_bound; intro δ dp
    obtain ⟨K,extract⟩:=triangle_core δ dp
    obtain ⟨P,small⟩:=sparse (δ/4) (by positivity)
    obtain ⟨N,hN⟩:=exists_nat_ge (4*(P:ℝ)/δ)
    filter_upwards [eventually_ge_atTop (max K N)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n≤⌊δ*(n:ℝ)^2⌋₊ := by
      apply csSup_le'; rintro _ ⟨U,size,finite,cap,rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²)=U := finite.coe_toFinset
      have sz : S.card=n := (Set.ncard_eq_toFinset_card U finite).symm.trans size
      apply Nat.le_floor; by_contra! many
      obtain ⟨Q,shape,qcap,qn,keep,_,all⟩:=extract S (sz ▸ (le_max_left ..).trans hn) (eq ▸ cap)
        (by simpa only [sz,eq] using many.le)
      have enough : P≤Q.card := by
        have h : 4*(P:ℝ)/δ≤n := hN.trans (by exact_mod_cast (le_max_right ..).trans hn)
        have hh := (div_le_iff₀ dp).mp h; rw [sz] at keep
        exact_mod_cast (by linarith : (P:ℝ)≤Q.card)
      obtain ⟨p,hp,low⟩:=small Q enough shape qcap
      have len : (Q.card:ℝ)≤S.card := by exact_mod_cast qn
      have h := mul_le_mul_of_nonneg_left len dp.le
      have high:=all p hp; linarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg dp.le (sq_nonneg _)))

end Erdos101TriangleCore

/- Every pair on almost every four-point line has many common rich neighbors. -/
noncomputable section
namespace Erdos101SideNeighbors
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideTriangles
open Erdos101SideReduction Erdos101SideCore Finset SimpleGraph TripartiteFromTriangles
open scoped Classical

def common (S : Finset ℝ²) (A : Finset Line) (p q : S) := univ.filter (fun x =>
  (Erdos101SideTriangles.graph S A).Adj p x ∧ (Erdos101SideTriangles.graph S A).Adj q x)

private theorem rich_adj {S : Finset ℝ²} {A : Finset Line} {L : Line} (proper : L∈determined S) (hl : L∈A)
    {a b : S} (al : a.val∈L) (bl : b.val∈L) (ne : a≠b) : (Erdos101SideTriangles.graph S A).Adj a b :=
  ⟨ne,(unique_line proper al bl (fun e => ne (Subtype.ext e))) ▸ hl⟩

/-- Mark any pair on each line of a dense subfamily. Across these pairs,
there are cubically many choices of a common neighbor along lines of the
original family. -/
theorem pair_mass {S : Finset ℝ²} {A B : Finset Line} (ba : B⊆A) (af : A⊆four S)
    (a b : B → S) (al : ∀L,(a L).val∈L.val) (bl : ∀L,(b L).val∈L.val) (ab : ∀L,a L≠b L)
    {θ : ℝ} (θp : 0<θ) (dense : θ*(S.card:ℝ)^2≤B.card) :
    triangleRemovalBound (θ/9)*(S.card:ℝ)^3 ≤ ∑L : B,((common S A (a L) (b L)).card:ℝ) := by
  have proper (L : B) := (mem_filter.mp (af (ba L.property))).1
  have third (L : B) : ∃c : S,c.val∈L.val ∧ a L≠c ∧ b L≠c := by
    let Q := onLine S L.val
    have hq : Q.card=4 := (on_card S L.val).trans (mem_filter.mp (af (ba L.property))).2
    have num := card_le_card_sdiff_add_card (s:=Q) (t:={a L,b L})
    have two : ({a L,b L} : Finset S).card=2 := card_pair (ab L)
    obtain ⟨c,hc⟩:=card_pos.mp (show 0<(Q\{a L,b L}).card by omega)
    obtain ⟨cq,off⟩:=mem_sdiff.mp hc; simp only [mem_insert,mem_singleton] at off
    exact ⟨c,mem_on.mp cq,fun e => off (.inl e.symm),fun e => off (.inr e.symm)⟩
  choose c cl ac bc using third
  have det (u v : B → S) (ul : ∀L,(u L).val∈L.val) (vl : ∀L,(v L).val∈L.val) (uv : ∀L,u L≠v L)
      {L K : B} (e : u L=u K) (f : v L=v K) : L=K := by
    apply Subtype.ext
    exact (unique_line (proper L) (ul L) (vl L) (fun h => uv L (Subtype.ext h))).symm.trans
      (unique_line (proper K) (e.symm ▸ ul K) (f.symm ▸ vl K) (fun h => uv L (Subtype.ext h)))
  let record (L : B) := (a L,b L,c L)
  let T := univ.image record
  have unpack {x y z : S} (h : (x,y,z)∈T) : ∃L : B,a L=x ∧ b L=y ∧ c L=z := by
    obtain ⟨L,_,eq⟩:=mem_image.mp h
    exact ⟨L,congrArg Prod.fst eq,congrArg (fun u => u.2.1) eq,congrArg (fun u => u.2.2) eq⟩
  have : ExplicitDisjoint T := by
    constructor
    · intro x y z x' h h'; obtain ⟨L,ax,by',cz⟩:=unpack h; obtain ⟨K,ak,bk,ck⟩:=unpack h'
      exact ax.symm.trans ((congrArg a (det b c bl cl bc (by'.trans bk.symm) (cz.trans ck.symm))).trans ak)
    · intro x y z y' h h'; obtain ⟨L,ax,by',cz⟩:=unpack h; obtain ⟨K,ak,bk,ck⟩:=unpack h'
      exact by'.symm.trans ((congrArg b (det a c al cl ac (ax.trans ak.symm) (cz.trans ck.symm))).trans bk)
    · intro x y z z' h h'; obtain ⟨L,ax,by',cz⟩:=unpack h; obtain ⟨K,ak,bk,ck⟩:=unpack h'
      exact cz.symm.trans ((congrArg c (det a b al bl ab (ax.trans ak.symm) (by'.trans bk.symm))).trans ck)
  have inj : Function.Injective record := fun _ _ eq => det a b al bl ab (congrArg Prod.fst eq) (congrArg (fun u => u.2.1) eq)
  have size : T.card=B.card := by simp [T,card_image_of_injective _ inj]
  have far : (TripartiteFromTriangles.graph T).FarFromTriangleFree (θ/9) := by
    apply farFromTriangleFree; push_cast; rw [size]
    calc _ = θ*(S.card:ℝ)^2 := by simp only [Fintype.card_coe]; ring
         _ ≤ _ := dense
  let C := (TripartiteFromTriangles.graph T).cliqueFinset 3
  let panels (L : B) := (common S A (a L) (b L)).image (fun z => toTriangle (a L,b L,z))
  have cover : C⊆univ.biUnion panels := by
    intro t ht; obtain ⟨i,j,k,hij,hik,hjk,rfl⟩:=SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    obtain ⟨x,y,z,he,hxy,hxz,hyz⟩:=graph_triple hij hik hjk
    obtain ⟨w,hw⟩:=Graph.in₀₁_iff.mp hxy; obtain ⟨L,ax,by',_⟩:=unpack hw
    obtain ⟨w',hw'⟩:=Graph.in₀₂_iff.mp hxz; obtain ⟨I,ai,_,ci⟩:=unpack hw'
    obtain ⟨w'',hw''⟩:=Graph.in₁₂_iff.mp hyz; obtain ⟨J,_,bj,cj⟩:=unpack hw''
    refine mem_biUnion.mpr ⟨L,mem_univ _,mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩⟩
    · rw [ax,←ai,←ci]; exact rich_adj (proper I) (ba I.property) (al I) (cl I) (ac I)
    · rw [by',←bj,←cj]; exact rich_adj (proper J) (ba J.property) (bl J) (cl J) (bc J)
    · rw [ax,by']; ext v
      simpa only [toTriangle_apply,mem_insert,mem_singleton] using Finset.ext_iff.mp he v
  have upper : C.card≤∑L : B,(common S A (a L) (b L)).card :=
    ((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum (fun _ _ => card_image_le))
  have lower : triangleRemovalBound (θ/9)*(S.card:ℝ)^3 ≤ C.card := by
    apply le_trans _ far.le_card_cliqueFinset
    apply mul_le_mul_of_nonneg_left _ (triangleRemovalBound_pos (by positivity : 0<θ/9)).le
    have nums : S.card ≤ Fintype.card (S ⊕ S ⊕ S) := by simp only [Fintype.card_sum,Fintype.card_coe]; omega
    exact_mod_cast Nat.pow_le_pow_left nums 3
  exact lower.trans (by exact_mod_cast upper)

end Erdos101SideNeighbors

/- Quantitative pairwise extensions off a selected four-point line. -/
noncomputable section
namespace Erdos101SideNeighbors
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideTriangles
open Erdos101SideReduction Erdos101SideCore Finset SimpleGraph
open scoped Classical

def exterior (S : Finset ℝ²) (A : Finset Line) (L : Line) (p q : S) := (common S A p q)\onLine S L

def poor (S : Finset ℝ²) (A : Finset Line) (c : ℝ) := A.filter (fun L =>
  ∃p q : S, p.val∈L ∧ q.val∈L ∧ p≠q ∧ ((exterior S A L p q).card:ℝ)<c*S.card)

/-- Given any tolerance, all but that tolerance times n² lines have
linearly many exterior common neighbors for *each* of their six pairs. -/
theorem few_poor (θ : ℝ) (tp : 0<θ) : ∃c : ℝ, 0<c ∧ ∃N : ℕ, ∀S : Finset ℝ², N≤S.card →
    ∀A⊆four S, ((poor S A c).card:ℝ)<θ*(S.card:ℝ)^2 := by
  let t:=triangleRemovalBound (θ/9)
  have pos : 0<t := triangleRemovalBound_pos (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_ge (16/t)
  refine ⟨t/2,by positivity,max 1 N,?_⟩
  intro S big A af; by_contra! dense
  let B:=poor S A (t/2)
  have small (L : B) := (mem_filter.mp L.property).2
  choose a b al bl ab bound using small
  have npos : (0:ℝ)<S.card := by exact_mod_cast (show 0<S.card from (le_max_left ..).trans big)
  have mass:=pair_mass (B:=B) (A:=A) (filter_subset ..) af a b al bl ab tp dense
  have each (L : B) : ((common S A (a L) (b L)).card:ℝ) ≤ t/2*S.card+4 := by
    have h := card_le_card_sdiff_add_card (s:=common S A (a L) (b L)) (t:=onLine S L.val)
    rw [on_card,(mem_filter.mp (af (mem_filter.mp L.property).1)).2] at h
    have hc : ((common S A (a L) (b L)).card:ℝ) ≤ (exterior S A L.val (a L) (b L)).card+(4:ℝ) := by exact_mod_cast h
    have low:=bound L; linarith
  have num : (B.card:ℝ)≤(S.card:ℝ)^2 := by exact_mod_cast (card_le_card ((filter_subset ..).trans af) : B.card≤(four S).card).trans (four_le_square S)
  have sum : (∑L : B,((common S A (a L) (b L)).card:ℝ))≤(S.card:ℝ)^2*(t/2*S.card+4) := calc
    _ ≤ ∑ _L : B,(t/2*S.card+4) := sum_le_sum (fun L _ => each L)
    _ = (B.card:ℝ)*(t/2*S.card+4) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right num (by positivity)
  have nbound : 16/t≤S.card := hN.trans (by exact_mod_cast (le_max_right ..).trans big)
  have scale:=mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp nbound) (sq_nonneg (S.card:ℝ))
  change t*(S.card:ℝ)^3≤_ at mass
  nlinarith only [mass,sum,scale,sq_pos_of_pos npos]

def well (S : Finset ℝ²) (A : Finset Line) (c : ℝ) := A\poor S A c

theorem well_pairs {S : Finset ℝ²} {A : Finset Line} {c : ℝ} {L : Line} (hl : L∈well S A c)
    {p q : S} (pl : p.val∈L) (ql : q.val∈L) (ne : p≠q) : c*S.card≤(exterior S A L p q).card := by
  by_contra! h; exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1,p,q,pl,ql,ne,h⟩)

theorem many_well (δ : ℝ) (dp : 0<δ) : ∃c : ℝ,0<c ∧ ∃N : ℕ, ∀S : Finset ℝ²,N≤S.card →
    ∀A⊆four S,δ*(S.card:ℝ)^2≤A.card → δ*(S.card:ℝ)^2/2≤(well S A c).card := by
  obtain ⟨c,cp,N,few⟩:=few_poor (δ/2) (by positivity)
  refine ⟨c,cp,N,?_⟩; intro S big A af dense
  have part : (A.card:ℝ) ≤ (well S A c).card+((poor S A c).card:ℝ) := by exact_mod_cast (card_le_card_sdiff_add_card (s:=A) (t:=poor S A c))
  have low:=few S big A af; nlinarith only [dense,low,part]

end Erdos101SideNeighbors

/- Lines through points of a prescribed horizon become parallel lines
of four specified slopes. -/
noncomputable section
namespace Erdos101Horizon
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideProjective Erdos101SideMap Finset
open scoped Classical Matrix

def axis (i : Fin 2) : Weight := if i=0 then ![0,1,0] else ![0,0,1]
def oneForm : Weight := ![1,0,0]
def chart (a b : ℝ²) (i : Fin 2) : Mat := ![normal a b-oneForm-axis i,oneForm,axis i]
def height (a b p : ℝ²) := ev p (normal a b)
def level (k : ℝ) (z : ℝ²) := z 1-k*z 0

theorem chart_unit {a b : ℝ²} {i : Fin 2} (ne : a i≠b i) : (chart a b i).det≠0 := by
  rw [Matrix.det_fin_three]
  fin_cases i
  · change a 0≠b 0 at ne
    simpa [chart,oneForm,axis,normal,sub_eq_zero] using ne.symm
  · change a 1≠b 1 at ne
    simp [chart,oneForm,axis,normal]; intro eq; apply ne; linarith

@[simp] theorem axis_eval (p : ℝ²) (i : Fin 2) : ev p (axis i)=p i := by fin_cases i <;> simp [axis,ev_apply]
@[simp] theorem one_eval (p : ℝ²) : ev p oneForm=1 := by simp [oneForm,ev_apply]
@[simp] theorem chart_den (a b p : ℝ²) (i : Fin 2) : denominator (chart a b i) p=height a b p := by
  unfold denominator; rw [Fin.sum_univ_three,column_apply,column_apply,column_apply]
  change ev p (normal a b-oneForm-axis i)+ev p oneForm+ev p (axis i)=ev p (normal a b)
  simp; ring

@[simp] theorem chart_level (a b p : ℝ²) (i : Fin 2) (k : ℝ) :
    level k (point (chart a b i) p)=(p i-k)/height a b p := by
  change column (chart a b i) p 2 / denominator _ p-k*(column (chart a b i) p 1 / denominator _ p)=_
  rw [chart_den,column_apply,column_apply]
  change ev p (axis i)/_-k*(ev p oneForm/_)=_
  rw [axis_eval,one_eval,sub_div]; ring

/-- On the chosen horizon the selected affine coordinate is injective. -/
theorem separates {a b p q : ℝ²} {i : Fin 2} (ne : a i≠b i) (pl : p∈line[ℝ,a,b]) (ql : q∈line[ℝ,a,b])
    (eq : p i=q i) : p=q := by
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp pl
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ql
  have e : (s-t)*(b i-a i)=0 := by simp [AffineMap.lineMap_apply_module] at eq; linear_combination eq
  have st := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne.symm))
  rw [st]

private theorem identity (a b p x y : ℝ²) (i : Fin 2) :
    (x i-p i)*height a b y-(y i-p i)*height a b x=
      (b i-a i)*ev y (normal p x)+(x i-y i)*height a b p := by
  fin_cases i <;> simp [height,ev_apply,normal] <;> ring

/-- In the new chart all joins to a horizon point `p` are the levels
of the affine function `z₁ - pᵢ z₀`. The statement holds for every pair
of finite points. -/
theorem level_iff {a b p x y : ℝ²} {i : Fin 2} (ne : a i≠b i) (pl : p∈line[ℝ,a,b])
    (xf : x∉line[ℝ,a,b]) (yf : y∉line[ℝ,a,b]) :
    level (p i) (point (chart a b i) y)=level (p i) (point (chart a b i) x) ↔ y∈line[ℝ,p,x] := by
  have ab : a≠b := fun e => ne (congrArg (fun z : ℝ² => z i) e)
  have xnz : height a b x≠0 := fun h => xf ((on_line ab).mp h)
  have ynz : height a b y≠0 := fun h => yf ((on_line ab).mp h)
  have pz : height a b p=0 := (on_line ab).mpr pl
  have px : p≠x := fun e => xf (e ▸ pl)
  rw [chart_level,chart_level,div_eq_div_iff ynz xnz,←on_line px]
  have id := identity a b p x y i; rw [pz,mul_zero,add_zero] at id
  constructor
  · intro e; have h : (b i-a i)*ev y (normal p x)=0 := by linarith only [id,e]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne.symm)
  · intro e; rw [e,mul_zero] at id; linarith only [id]

end Erdos101Horizon

/- Deleting four collinear points turns all their remaining incidences
into triple fibers of four fixed real directions. -/
noncomputable section
namespace Erdos101Horizon
open EuclideanGeometry Erdos101PlaneChambers Erdos101Melchior Erdos101SideProjective Erdos101SideMap
open Erdos101SideReduction Erdos101SideCore Erdos101SideNeighbors Erdos101SideTriangles Erdos101SideTransport Finset
open scoped Classical

def off (S : Finset ℝ²) (L : Line) := S\incident S L
@[simp] theorem off_iff {S : Finset ℝ²} {L : Line} {p : ℝ²} : p∈off S L ↔ p∈S ∧ p∉L := by simp [off,incident]; tauto

def fiber (Q : Finset ℝ²) (d : ℝ) (z : ℝ²) := Q.filter (fun w => level d w=level d z)
def simultaneous (Q : Finset ℝ²) (d e : ℝ) := Q.filter (fun z => (fiber Q d z).card=3 ∧ (fiber Q e z).card=3)

private theorem finite_off {S : Finset ℝ²} {a b : ℝ²} {i : Fin 2} (ne : a i≠b i) {p : ℝ²}
    (hp : p∈off S (line[ℝ,a,b])) : denominator (chart a b i) p≠0 := by
  rw [chart_den]; exact fun e => (off_iff.mp hp).2 ((on_line (fun h => ne (congrArg (fun x : ℝ² => x i) h))).mp e)

/-- Each fiber in a distinguished direction is exactly the set of finite
points on the corresponding original line. One point was on the horizon. -/
theorem fiber_count {S : Finset ℝ²} {a b p x : ℝ²} {i : Fin 2} (as' : a∈S) (bs : b∈S)
    (ne : a i≠b i) (ps : p∈S) (pl : p∈line[ℝ,a,b]) (xf : x∈off S (line[ℝ,a,b])) :
    (fiber ((off S (line[ℝ,a,b])).image (point (chart a b i))) (p i) (point (chart a b i) x)).card+1=mult S (line[ℝ,p,x]) := by
  let L := line[ℝ,a,b]; let J := line[ℝ,p,x]; let U := off S L; let g := point (chart a b i)
  have properL : L∈determined S := mem_determined.mpr ⟨a,as',b,bs,fun e => ne (congrArg (fun z : ℝ² => z i) e),rfl⟩
  have properJ : J∈determined S := mem_determined.mpr ⟨p,ps,x,(off_iff.mp xf).1,fun e => (off_iff.mp xf).2 (e ▸ pl),rfl⟩
  have separates' {y : ℝ²} (yp : y≠p) (yj : y∈J) (yl : y∈L) : False := by
    have e : L=J := (unique_line properL pl yl yp.symm).symm.trans (unique_line properJ (left_mem_affineSpan_pair ..) yj yp.symm)
    exact (off_iff.mp xf).2 ((congrArg (fun K : Line => x∈K) e).mpr (right_mem_affineSpan_pair ℝ p x))
  have erased : incident U J=(incident S J).erase p := by
    ext y; constructor
    · intro hy; obtain ⟨yu,yj⟩:=mem_filter.mp hy; obtain ⟨ys,off'⟩:=off_iff.mp yu
      exact mem_erase.mpr ⟨fun e => off' (e ▸ pl),mem_filter.mpr ⟨ys,yj⟩⟩
    · intro hy; obtain ⟨yp,yh⟩:=mem_erase.mp hy; obtain ⟨ys,yj⟩:=mem_filter.mp yh
      exact mem_filter.mpr ⟨off_iff.mpr ⟨ys,separates' yp yj⟩,yj⟩
  have e : fiber (U.image g) (p i) (g x)=(incident U J).image g := by
    ext w; constructor
    · intro hw; obtain ⟨wq,same⟩:=mem_filter.mp hw; obtain ⟨y,yu,rfl⟩:=mem_image.mp wq
      exact mem_image_of_mem _ (mem_filter.mpr ⟨yu,(level_iff ne pl (off_iff.mp xf).2 (off_iff.mp yu).2).mp same⟩)
    · intro hw; obtain ⟨y,hy,rfl⟩:=mem_image.mp hw; obtain ⟨yu,yj⟩:=mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ yu,(level_iff ne pl (off_iff.mp xf).2 (off_iff.mp yu).2).mpr yj⟩
  have inj : Set.InjOn g (U : Set ℝ²) := inj_on (chart_unit ne) (fun _ hp => finite_off ne hp)
  change (fiber (U.image g) (p i) (g x)).card+1=_
  rw [e,card_image_of_injOn (s:=incident U J) (inj.mono (coe_subset.mpr (filter_subset ..))),erased]
  exact card_erase_add_one (mem_filter.mpr ⟨ps,left_mem_affineSpan_pair ..⟩)

/-- A hypothetical dense example can lose just four points and acquire
four distinct slopes. No line of any of these slopes has more than three
points. For each of the six pairs of slopes, a positive fraction of all
points simultaneously lie on triple lines of both slopes. -/
theorem four_directions (δ : ℝ) (dp : 0<δ) : ∃c : ℝ,0<c ∧ ∃N : ℕ, ∀S : Finset ℝ², N≤S.card →
    NonCollinearFor 5 (S : Set ℝ²) → δ*(S.card:ℝ)^2≤(linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃Q : Finset ℝ²,Q.card+4=S.card ∧ NonCollinearFor 5 (Q : Set ℝ²) ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ (linesWithPointsFor 4 (Q : Set ℝ²)).ncard+4*S.card ∧
      ∃D : Finset ℝ,D.card=4 ∧ (∀d∈D,∀z∈Q,(fiber Q d z).card≤3) ∧
        ∀d∈D,∀e∈D,d≠e → c*S.card≤(simultaneous Q d e).card := by
  obtain ⟨c,cp,N,body⟩:=many_well δ dp
  refine ⟨c,cp,max 1 N,?_⟩; intro S big cap dense; rw [←four_card] at dense
  have npos : (0:ℝ)<S.card := by exact_mod_cast (show 0<S.card from (le_max_left ..).trans big)
  have mass:=body S ((le_max_right ..).trans big) (four S) (Subset.refl _) dense
  have pos : (0:ℝ)<(well S (four S) c).card := lt_of_lt_of_le (by positivity) mass
  obtain ⟨L,hl⟩:=card_pos.mp (show 0<(well S (four S) c).card by exact_mod_cast pos)
  have lf := (mem_sdiff.mp hl).1; obtain ⟨prop,rich⟩:=mem_filter.mp lf
  obtain ⟨a,as',b,bs,ab,rfl⟩:=mem_determined.mp prop
  obtain ⟨i,di⟩ : ∃i : Fin 2,a i≠b i := by by_contra! eq; exact ab (by ext j; exact eq j)
  let L := line[ℝ,a,b]; let U:=off S L; let g:=point (chart a b i); let Q:=U.image g
  let D:=(incident S L).image (fun v => v i)
  have finite (p) (hp : p∈U) := finite_off di hp
  have us : U⊆S := sdiff_subset
  have capU := NonCollinearFor.subset (coe_subset.mpr us) cap
  obtain ⟨sizes,capQ,counts,_⟩:=invariants (chart_unit di) finite capU
  have split : U.card+4=S.card := (congrArg (U.card+·) rich).symm.trans (card_sdiff_add_card_eq_card (filter_subset ..))
  have lost : (S\U).card=4 := by rw [card_sdiff_of_subset us]; omega
  have dinj : Set.InjOn (fun v : ℝ² => v i) (incident S L : Set ℝ²) :=
    fun _ hx _ hy eq => separates di (mem_filter.mp hx).2 (mem_filter.mp hy).2 eq
  refine ⟨Q,sizes ▸ split,capQ,?_,D,(card_image_of_injOn dinj).trans rich,?_,?_⟩
  · rw [←four_card,←four_card]; change (four S).card≤(four (U.image (point (chart a b i)))).card+4*S.card
    rw [counts,←lost]; exact total_loss us
  · intro d hd z hz; obtain ⟨p,hp,rfl⟩:=mem_image.mp hd; obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    obtain ⟨ps,pl⟩:=mem_filter.mp hp
    have cnt:=fiber_count as' bs di ps pl hx; have lim:=capped (a:=p) (b:=x) cap
    change (fiber Q (p i) (g x)).card+1=mult S (line[ℝ,p,x]) at cnt
    change (fiber Q (p i) (g x)).card≤3; omega
  · intro d hd e he de; obtain ⟨p,hp,rfl⟩:=mem_image.mp hd; obtain ⟨q,hq,rfl⟩:=mem_image.mp he
    obtain ⟨ps,pl⟩:=mem_filter.mp hp; obtain ⟨qs,ql⟩:=mem_filter.mp hq
    let pp : S:=⟨p,ps⟩; let qq : S:=⟨q,qs⟩
    have pq : pp≠qq := fun h => de (congrArg (fun z : S => z.val i) h)
    let E:=exterior S (four S) L pp qq
    have bound:=well_pairs hl (p:=pp) (q:=qq) pl ql pq
    have inside {x : S} (hx : x∈E) : x.val∈U := off_iff.mpr ⟨x.property,fun h => (mem_sdiff.mp hx).2 (mem_on.mpr h)⟩
    let image (x : S) := g x.val
    have inj : Set.InjOn image (E : Set S) := fun _ xh _ yh h => Subtype.ext (inj_on (chart_unit di) finite (inside xh) (inside yh) h)
    have cover : E.image image ⊆ simultaneous Q (p i) (q i) := by
      intro z hz; obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
      have adj:=(mem_filter.mp (mem_sdiff.mp hx).1).2
      have left:=fiber_count as' bs di ps pl (inside hx)
      have right:=fiber_count as' bs di qs ql (inside hx)
      have szp : mult S (line[ℝ,p,x.val])=4 := (mem_filter.mp adj.1.2).2
      have szq : mult S (line[ℝ,q,x.val])=4 := (mem_filter.mp adj.2.2).2
      rw [szp] at left; rw [szq] at right
      change (fiber Q (p i) (image x)).card+1=4 at left
      change (fiber Q (q i) (image x)).card+1=4 at right
      exact mem_filter.mpr ⟨mem_image_of_mem _ (inside hx),by omega,by omega⟩
    have card : E.card≤(simultaneous Q (p i) (q i)).card := (card_image_of_injOn inj).symm.le.trans (card_le_card cover)
    exact bound.trans (by exact_mod_cast card)

end Erdos101Horizon

/- Equivalence with the restriction to four directions with many triple fibers. -/
noncomputable section
namespace Erdos101Horizon
open EuclideanGeometry Erdos101SideReduction Erdos101SideCore Finset Filter Asymptotics
open scoped Classical Topology

def directional_gap : Prop := ∀c ε : ℝ,0<c → 0<ε → ∃N : ℕ,∀Q : Finset ℝ²,N≤Q.card →
  NonCollinearFor 5 (Q : Set ℝ²) → ∀D : Finset ℝ,D.card=4 →
    (∀d∈D,∀z∈Q,(fiber Q d z).card≤3) →
    (∀d∈D,∀e∈D,d≠e → c*Q.card≤(simultaneous Q d e).card) →
    ((linesWithPointsFor 4 (Q : Set ℝ²)).ncard:ℝ)<ε*(Q.card:ℝ)^2

/-- A uniform subquadratic estimate only for the specified four directions
already implies the full conjecture. Each direction can depend on the set. -/
theorem gap_iff : (type_of% @Erdos101.erdos_101) ↔ directional_gap := by
  constructor
  · intro full c ε _ ep
    obtain ⟨N,hN⟩:=eventually_atTop.mp (full.bound (show 0<ε/2 by positivity))
    refine ⟨max 1 N,?_⟩; intro Q big cap _ _ _ _
    have qp : (0:ℝ)<Q.card := by exact_mod_cast (show 0<Q.card from (le_max_left ..).trans big)
    have upper:=hN _ ((le_max_right ..).trans big)
    change ‖(Erdos101.numLinesWithFourPointMax Q.card:ℝ)‖≤ε/2*‖(Q.card:ℝ)^2‖ at upper
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at upper
    have cnt : (linesWithPointsFor 4 (Q : Set ℝ²)).ncard≤Erdos101.numLinesWithFourPointMax Q.card := by
      apply le_csSup
      · refine ⟨Q.card^2,?_⟩; rintro _ ⟨U,sz,finite,_,rfl⟩
        let S:=finite.toFinset; have e : (S : Set ℝ²)=U := finite.coe_toFinset
        have sc : S.card=Q.card := (Set.ncard_eq_toFinset_card U finite).symm.trans sz
        rw [←e,←four_card,←sc]; exact four_le_square S
      · exact ⟨(Q : Set ℝ²),Set.ncard_coe_finset _,Q.finite_toSet,cap,rfl⟩
    have h : ((linesWithPointsFor 4 (Q : Set ℝ²)).ncard:ℝ)≤Erdos101.numLinesWithFourPointMax Q.card := by exact_mod_cast cnt
    nlinarith only [h,upper,mul_pos ep (sq_pos_of_pos qp)]
  · intro test; apply IsLittleO.of_bound; intro δ dp
    obtain ⟨c,cp,N,extract⟩:=four_directions δ dp
    obtain ⟨P,small⟩:=test c (δ/2) cp (by positivity)
    obtain ⟨K,hK⟩:=exists_nat_ge (8/δ)
    filter_upwards [eventually_ge_atTop (max N (max K (P+4)))] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n≤⌊δ*(n:ℝ)^2⌋₊ := by
      apply csSup_le'; rintro _ ⟨U,size,finite,cap,rfl⟩
      let S:=finite.toFinset; have e : (S : Set ℝ²)=U := finite.coe_toFinset
      have sz : S.card=n := (Set.ncard_eq_toFinset_card U finite).symm.trans size
      apply Nat.le_floor; by_contra! many
      obtain ⟨Q,sizes,qcap,loss,D,four,three,both⟩:=extract S (sz ▸ (le_max_left ..).trans hn) (e ▸ cap)
        (by simpa only [sz,e] using many.le)
      have enough : P+4≤n := (le_max_right ..).trans ((le_max_right ..).trans hn)
      rw [sz] at sizes
      have qn : (Q.card:ℝ)≤n := by exact_mod_cast (show Q.card≤n by omega)
      have valid (d hd l hl ne) : c*Q.card≤(simultaneous Q d l).card :=
        (mul_le_mul_of_nonneg_left (sz ▸ qn) cp.le).trans (both d hd l hl ne)
      have less:=small Q (by omega) qcap D four three valid
      have bnd : 8/δ≤n := hK.trans (by exact_mod_cast (le_max_left ..).trans ((le_max_right ..).trans hn))
      have ln:=mul_le_mul_of_nonneg_right ((div_le_iff₀ dp).mp bnd) (Nat.cast_nonneg n : (0:ℝ)≤n)
      rw [sz,e] at loss
      have lr : ((linesWithPointsFor 4 U).ncard:ℝ)≤(linesWithPointsFor 4 (Q : Set ℝ²)).ncard+4*(n:ℝ) := by exact_mod_cast loss
      have qr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) qn 2) dp.le
      nlinarith only [many,less,lr,qr,ln]
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg dp.le (sq_nonneg _)))

end Erdos101Horizon
