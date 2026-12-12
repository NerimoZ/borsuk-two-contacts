import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Bound
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FunProp

/-!
# Two contacts of a minimum ball

This file is self-contained over Mathlib v4.19.0. The input metric is the Euclidean
metric on EuclideanSpace ℝ (Fin d). All the named results are in Borsuk47.

* borsuk8 gives the actual coloring into Fin 47. It uses the elementary
  finite-generator rotation. See borsuk4, borsuk5, borsuk6 and borsuk7 as well.
* contact46 needs a diameter pair of the closure on a minimum enclosing sphere.
* uniform47 gives one positive proportional improvement for every input.
* b8_le_47 and b_le_N_add_three use the two least integers defined in Part IX.
  b_works and N_works prove that both minima are attained.
* The general spherical-cover argument is in Part VIII. The concrete proof
  does not require it. Part X checks the arithmetic separately in the kernel.

Scalar notation: a in Frame is the parameter alpha of the paper. Capital Z
is the first coordinate, B the second, and H the horizontal projection. The
slack of an interior point is retained. Covered records compact witnesses
before assigning labels, while PartitionBound bounds the diameters of the
actual disjoint fibers after restriction to the original (possibly open) set.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Borsuk47

/-! ## I. Scalar inequalities for Section 2 -/

/-! ### 01. Two positive quartic certificates and the side inequalities -/

section
set_option maxHeartbeats 1200000

noncomputable def quartic (x : ℝ) := 1 + 30*x - 287*x^2 + 384*x^3 + 1024*x^4

theorem quartic_pos {x : ℝ} (lo : 1/8 ≤ x) (hi : x ≤ 1/3) : 0 < quartic x := by
  by_cases k : x ≤ 1/5
  · have h : quartic x * (1/5-1/8)^4 =
        81/64*(1/5-x)^4 + 621/160*(1/5-x)^3*(x-1/8) +
        6057/1600*(1/5-x)^2*(x-1/8)^2 + 171/125*(1/5-x)*(x-1/8)^3 +
        144/625*(x-1/8)^4 := by unfold quartic; ring
    have l : 0 ≤ x-1/8 := sub_nonneg.mpr lo
    have u : 0 ≤ 1/5-x := sub_nonneg.mpr k
    have g : 0 < 1/5-x ∨ 0 < x-1/8 := by by_cases p : 0 < 1/5-x; exact Or.inl p; exact Or.inr (by linarith)
    have pos : 0 < quartic x * (1/5-1/8)^4 := by
      rw [h]
      rcases g with g|g <;> positivity
    exact pos_of_mul_pos_left pos (by norm_num)
  · have l : 0 < x-1/5 := sub_pos.mpr (lt_of_not_ge k)
    have u : 0 ≤ 1/3-x := sub_nonneg.mpr hi
    have h : quartic x * (1/3-1/5)^4 =
        144/625*(1/3-x)^4 + 16/125*(1/3-x)^3*(x-1/5) +
        532/225*(1/3-x)^2*(x-1/5)^2 + 1096/135*(1/3-x)*(x-1/5)^3 +
        484/81*(x-1/5)^4 := by unfold quartic; ring
    have pos : 0 < quartic x * (1/3-1/5)^4 := by rw [h]; positivity
    exact pos_of_mul_pos_left pos (by norm_num)

theorem side_margin {x r s u v : ℝ} (lo : 1/8 ≤ x) (hi : x ≤ 1/3)
    (r2 : r^2 ≤ 7/16) (sm : 3/4 ≤ s)
    (v0 : 0 ≤ v) (hu : u^2 = (1-3*x)/4) (hv : v^2 = (1+x)/4) :
    x + r*u < s*v := by
  have a : 0 ≤ x := by linarith
  have h : (48*x*v)^2 < (1+15*x+32*x^2)^2 := by
    have e : (1+15*x+32*x^2)^2 - (48*x*v)^2 = quartic x := by
      unfold quartic
      linear_combination -2304*x^2 * hv
    linarith only [e, quartic_pos lo hi]
  have p : 48*x*v < 1+15*x+32*x^2 := by
    by_contra! bad
    exact (not_le.mpr h) (pow_le_pow_left₀ (by positivity) bad 2)
  have vmin : 1/2 < v := by nlinarith only [v0,hv,lo]
  have hsq : (r*u)^2 < (3/4*v-x)^2 := by
    calc
      _ = r^2*u^2 := mul_pow _ _ _
      _ ≤ 7/16*u^2 := mul_le_mul_of_nonneg_right r2 (sq_nonneg u)
      _ < _ := by linarith only [p,hu,hv]
  have hbase : r*u < 3/4*v-x := by
    by_contra! bad
    exact (not_le.mpr hsq) (pow_le_pow_left₀ (by linarith only [vmin, hi]) bad 2)
  linarith only [hbase,mul_le_mul_of_nonneg_right sm v0]

theorem no_large_t {x z r s u v t d : ℝ} (lo : 1/8 ≤ x) (hi : x ≤ 1/3)
    (r0 : 0 < r) (r2 : r^2 ≤ 7/16) (sm : 3/4 ≤ s)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : u^2 = (1-3*x)/4) (hv : v^2 = (1+x)/4)
    (side : u*z+v*t ≤ (1-x)/2)
    (cap : s*t ≤ x+r*z+d) (ball : 2*d ≤ 1-z^2-t^2) : t < s := by
  by_contra! bad
  have tt : 3/4 ≤ t := sm.trans bad
  have main : 3*s^2-1-2*x+z^2 ≤ 2*r*z := by
    nlinarith only [cap,ball,sm,bad,tt, mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ t+3*s by linarith)]
  have ss : 9/16 ≤ s^2 := by nlinarith only [sm]
  have zz : 0 < z := pos_of_mul_pos_right (show 0 < (2*r)*z by nlinarith only [main,ss,hi,sq_nonneg z])
    (by positivity)
  by_cases k : 1/5 ≤ x
  · have vm : 8/15 < v := by nlinarith only [hv,k,v0]
    have : 2/5 < v*t := by nlinarith only [vm,tt]
    linarith only [side,this,k,mul_nonneg u0 zz.le]
  · have rmax : r < 2/3 := by nlinarith only [r2]
    have zmin : 21/100 < z := by nlinarith only [rmax,zz,main,ss,k,sq_nonneg z]
    have umin : 31/100 < u := by nlinarith only [hu,u0,k]
    have vmin : 53/100 < v := by nlinarith only [hv,v0,lo]
    have s1 := mul_lt_mul_of_pos_left zmin (show 0 < u by linarith)
    have s2 := mul_le_mul_of_nonneg_left tt v0
    linarith only [lo,umin,vmin,s1,s2,side]

end

/-! ### 02. The scalar gap and successive clipping -/

section
set_option maxHeartbeats 800000

noncomputable def gap (a z t d w b e : ℝ) := a + d + e + z*w - t*b

theorem gap_swap (a z t d w b e : ℝ) : gap a z t d w b e = gap a w b e z t d := by
  unfold gap; ring

theorem gap_master {a r s z t d w b e : ℝ} (h : s*t ≤ a+r*z+d) :
    (s-b)*t + z*(w-r) + e ≤ gap a z t d w b e := by
  unfold gap; linarith

theorem gap_neg {a r s z t d w b e : ℝ} (h : s*t ≤ a+r*z+d)
    (t0 : 0 ≤ t) (e0 : 0 ≤ e) (hb : b ≤ s) (wr : w < r) (hz : z < 0) :
    0 < gap a z t d w b e := by
  apply lt_of_lt_of_le _ (gap_master h)
  have zpos : 0 < z*(w-r) := mul_pos_of_neg_of_neg hz (sub_neg.mpr wr)
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hb) t0) zpos) e0

theorem gap_clip {a r s z t d w b e : ℝ} (hs : 0 < s)
    (t0 : 0 ≤ t) (ts : t ≤ s) (bs : b ≤ s)
    (d0 : 0 ≤ d) (e0 : 0 ≤ e) (ha : 0 ≤ a+r*z)
    (ht : s*t ≤ a+r*z+d) (hb : s*b ≤ a+r*w+e) :
    a + z*w - min t ((a+r*z)/s) * min b ((a+r*w)/s) ≤ gap a z t d w b e := by
  let f := min t ((a+r*z)/s)
  let g := min b ((a+r*w)/s)
  have f0 : 0 ≤ f := le_min t0 (div_nonneg ha hs.le)
  have ft : f ≤ t := min_le_left _ _
  have gb : g ≤ b := min_le_left _ _
  have hf : (t-f)*s ≤ d := by
    dsimp [f]
    rcases le_total t ((a+r*z)/s) with h|h
    · simpa [min_eq_left h] using d0
    · rw [min_eq_right h,sub_mul,div_mul_cancel₀ _ hs.ne']
      linarith
  have hg : (b-g)*s ≤ e := by
    dsimp [g]
    rcases le_total b ((a+r*w)/s) with h|h
    · simpa [min_eq_left h] using e0
    · rw [min_eq_right h,sub_mul,div_mul_cancel₀ _ hs.ne']
      linarith
  have h1 := (mul_le_mul_of_nonneg_left bs (sub_nonneg.mpr ft)).trans hf
  have h2 := (mul_le_mul_of_nonneg_left (ft.trans ts) (sub_nonneg.mpr gb)).trans hg
  change a + z*w - f*g ≤ a+d+e+z*w-t*b
  linarith only [h1,h2]

/-- A scalar affine function is positive on a segment if it is positive at both ends. -/
theorem segment_pos {c l z u : ℝ} (h0 : 0 < c) (h1 : 0 < c+u*l)
    (z0 : 0 ≤ z) (zu : z ≤ u) : 0 < c+z*l := by
  rcases le_total 0 l with k|k
  · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg z0 k)
  · exact lt_of_lt_of_le h1 (add_le_add_left (mul_le_mul_of_nonpos_right zu k) _)

theorem core_one {a r s u v z f : ℝ}
    (a0 : 0 < a) (u0 : 0 ≤ u) (v0 : 0 < v) (vs : v < s)
    (h : a+r*u < s*v) (hv : v^2 = a+u^2)
    (z0 : 0 ≤ z) (sf : s*f ≤ a+r*z) (fv : f ≤ v) :
    v*f ≤ a+u*z := by
  rcases le_total z u with zu|uz
  · have h0 : 0 < a*(s-v) := mul_pos a0 (sub_pos.mpr vs)
    have h1 : 0 < a*(s-v)+u*(s*u-v*r) := by
      linarith only [mul_lt_mul_of_pos_left h v0,congrArg (fun x : ℝ => s*x) hv]
    have h2 := segment_pos h0 h1 z0 zu
    apply le_of_mul_le_mul_left _ (v0.trans vs)
    linarith only [h2,mul_le_mul_of_nonneg_left sf v0.le]
  · linarith only [mul_le_mul_of_nonneg_left fv v0.le,
                    mul_le_mul_of_nonneg_left uz u0,hv]

theorem core_small {a r s u v z f w g : ℝ}
    (a0 : 0 < a) (v0 : 0 < v) (vs : v < s)
    (h : a+r*u < s*v) (z0 : 0 ≤ z) (zu : z ≤ u) (w0 : 0 ≤ w)
    (sf : s*f ≤ a+r*z) (g0 : 0 ≤ g) (gv : g ≤ v) (vg : v*g ≤ a+u*w) :
    f*g < a+z*w := by
  have s0 := v0.trans vs
  rcases eq_or_lt_of_le g0 with ge|gp
  · rw [← ge,mul_zero]
    exact add_pos_of_pos_of_nonneg a0 (mul_nonneg z0 w0)
  have h0 : 0 < a*(s-g) := mul_pos a0 (sub_pos.mpr (gv.trans_lt vs))
  have h1 : 0 < a*(s-g)+u*(s*w-r*g) := by
    linarith only [mul_lt_mul_of_pos_right h gp,mul_le_mul_of_nonneg_left vg s0.le]
  have h2 := segment_pos h0 h1 z0 zu
  apply lt_of_mul_lt_mul_left _ s0.le
  linarith only [h2,mul_le_mul_of_nonneg_right sf g0]

theorem core_pos {a r s u v z f w g : ℝ}
    (a0 : 0 < a) (u0 : 0 ≤ u) (v0 : 0 < v) (vs : v < s)
    (h : a+r*u < s*v) (hv : v^2 = a+u^2) (z0 : 0 ≤ z) (w0 : 0 ≤ w)
    (f0 : 0 ≤ f) (g0 : 0 ≤ g) (sf : s*f ≤ a+r*z) (sg : s*g ≤ a+r*w)
    (fv : f ≤ v) (gv : g ≤ v) : f*g < a+z*w := by
  rcases le_or_gt z u with zu|uz
  · exact core_small a0 v0 vs h z0 zu w0 sf g0 gv
      (core_one a0 u0 v0 vs h hv w0 sg gv)
  rcases le_or_gt w u with wu|uw
  · rw [mul_comm f g,mul_comm z w]
    exact core_small a0 v0 vs h w0 wu z0 sg f0 fv
      (core_one a0 u0 v0 vs h hv z0 sf fv)
  have h1 := mul_le_mul fv gv g0 v0.le
  have h2 := mul_lt_mul_of_pos_right uz (u0.trans_lt uw)
  have h3 := mul_le_mul_of_nonneg_left uw.le u0
  linarith only [h1,h2,h3,hv]

end

/-! ## II. Compactness, contacts and the projection in Section 1 -/

/-! ### 03. From compact witnesses to disjoint strict diameter classes -/

section
set_option maxHeartbeats 800000

section CompactCover
variable {E F : Type*} [MetricSpace E] [MetricSpace F]
  {K S : Set E} {D d : ℝ} {m n : ℕ}

/-- Pointwise safety. This alone does not bound the diameter on a nonclosed set. -/
noncomputable def Safe (D : ℝ) (K : Set E) : Prop := ∀ x ∈ K, ∀ y ∈ K, dist x y < D

/-- Covers keep their compact witnesses until the last restriction to the input. -/
noncomputable def Covered (n : ℕ) (D : ℝ) (K : Set E) : Prop :=
  ∃ C : Fin n → Set E, (∀ i, IsCompact (C i) ∧ Safe D (C i)) ∧
    ∀ x ∈ K, ∃ i, x ∈ C i

/-- A genuine partition with at most n colors. The classes are disjoint fibers.
The diameter here is the supremal diameter, also for a nonclosed input. -/
noncomputable def PartitionBound (n : ℕ) (S : Set E) : Prop :=
  ∃ c : E → Fin n, ∀ i, diam {x ∈ S | c x = i} < diam S

theorem Safe.diam_lt (h : Safe D K) (hk : IsCompact K) (hD : 0 < D) : diam K < D := by
  rcases K.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simpa using hD
  obtain ⟨p,hp,hm⟩ := (hk.prod hk).exists_isMaxOn
    (show (K ×ˢ K).Nonempty from ⟨(x,x),hx,hx⟩)
    (continuous_fst.dist continuous_snd).continuousOn
  apply lt_of_le_of_lt _ (h _ hp.1 _ hp.2)
  exact diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
    hm (show (a,b) ∈ K ×ˢ K from ⟨ha,hb⟩)

theorem Covered.build {ι : Type*} [Fintype ι] (card : Fintype.card ι ≤ n)
    (A : ι → Set E) (ha : ∀ i, IsCompact (A i) ∧ Safe D (A i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ A i) : Covered n D K := by
  let f := Fin.castLE card ∘ Fintype.equivFin ι
  have hf : Function.Injective f :=
    (Fin.castLE_injective card).comp (Fintype.equivFin ι).injective
  refine ⟨fun j => ⋃ i, ⋃ _ : f i = j, A i, fun j => ⟨?_,?_⟩,?_⟩
  · exact isCompact_iUnion fun i => isCompact_iUnion fun _ => (ha i).1
  · intro x hx y hy
    simp only [mem_iUnion] at hx hy
    obtain ⟨i,hi,xi⟩ := hx
    obtain ⟨k,hk,yk⟩ := hy
    obtain rfl := hf (hi.trans hk.symm)
    exact (ha i).2 x xi y yk
  · intro x hx
    obtain ⟨i,hi⟩ := cov x hx
    exact ⟨f i,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨rfl,hi⟩⟩⟩

theorem Covered.mono (h : Covered m D K) (hm : m ≤ n) (hs : S ⊆ K) :
    Covered n D S := by
  obtain ⟨C,hC,hcov⟩ := h
  exact Covered.build (by simpa using hm) C hC fun x hx => hcov x (hs hx)

theorem Covered.one (hk : IsCompact K) (h : Safe D K) : Covered 1 D K :=
  ⟨fun _ => K,fun _ => ⟨hk,h⟩,fun _ hx => ⟨0,hx⟩⟩

theorem Covered.union (h : Covered m D K) (g : Covered n D S) :
    Covered (m+n) D (K ∪ S) := by
  obtain ⟨C,hC,hcov⟩ := h
  obtain ⟨A,hA,ha⟩ := g
  refine Covered.build (ι := Fin m ⊕ Fin n) (by simp)
    (Sum.elim C A) (fun i => ?_) ?_
  · cases i with
    | inl i => exact hC i
    | inr i => exact hA i
  · intro x hx
    rcases hx with hx|hx
    · obtain ⟨i,hi⟩ := hcov x hx
      exact ⟨.inl i,hi⟩
    · obtain ⟨i,hi⟩ := ha x hx
      exact ⟨.inr i,hi⟩

theorem Covered.pull {T : Set F} (h : Covered n d T) (hk : IsCompact K)
    (f : E → F) (cont : Continuous f) (incl : MapsTo f K T)
    (lift : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < d → dist x y < D) :
    Covered n D K := by
  obtain ⟨C,hC,hcov⟩ := h
  refine ⟨fun i => K ∩ f ⁻¹' C i,fun i => ⟨hk.inter_right
    ((hC i).1.isClosed.preimage cont),?_⟩,?_⟩
  · exact fun x hx y hy => lift x hx.1 y hy.1 ((hC i).2 _ hx.2 _ hy.2)
  · intro x hx
    obtain ⟨i,hi⟩ := hcov (f x) (incl hx)
    exact ⟨i,hx,hi⟩

theorem Covered.partition (h : Covered n (diam S) K)
    (hs : S ⊆ K) (hd : 0 < diam S) (hn : 0 < n) : PartitionBound n S := by
  classical
  obtain ⟨C,hC,hcov⟩ := h
  have hsel : ∀ x : E, ∃ i, x ∈ S → x ∈ C i := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := hcov x (hs hx)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨⟨0,hn⟩,fun h => (hx h).elim⟩
  choose c hc using hsel
  refine ⟨c,fun i => lt_of_le_of_lt (diam_mono ?_ (hC i).1.isBounded)
    ((hC i).2.diam_lt (hC i).1 hd)⟩
  intro x hx
  rw [← hx.2]
  exact hc x hx.1

end CompactCover

end

/-! ### 04. Compact convex hulls with bounded support -/

section
set_option maxHeartbeats 800000

section CompactHull
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem card_affine {ι : Type*} [Fintype ι] {z : ι → E}
    (h : AffineIndependent ℝ z) : Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl e => simp
  | inr e =>
    obtain ⟨i⟩ := e
    have l := ((affineIndependent_iff_linearIndependent_vsub ℝ z i).mp h).fintype_card_le_finrank
    have c := Fintype.card_subtype_compl (fun j => j = i)
    rw [Fintype.card_subtype_eq] at c
    change Fintype.card {j // ¬ j = i} ≤ _ at l
    omega

/-- Pad a Carathéodory representation with zeros to use a single compact parameter space. -/
theorem compact_hull {S : Set E} (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  let n := Module.finrank ℝ E + 1
  let A := stdSimplex ℝ (Fin n) ×ˢ {z : Fin n → E | ∀ i, z i ∈ S}
  let f := fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i
  have hc : IsCompact A := (isCompact_stdSimplex _).prod (isCompact_pi_infinite fun _ => h)
  have hf : Continuous f := by unfold f; fun_prop
  suffices hc' : convexHull ℝ S = f '' A by rw [hc']; exact hc.image hf
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨ι,fi,z,w,hz,ha,hw,h₁,hs⟩ := eq_pos_convex_span_of_mem_convexHull hy
    let e := Fin.castLE (card_affine ha) ∘ Fintype.equivFin ι
    have he : Function.Injective e :=
      (Fin.castLE_injective _).comp (Fintype.equivFin ι).injective
    let v : Fin n → ℝ := Function.extend e w (fun _ => 0)
    let p : Fin n → E := Function.extend e z (fun _ => x)
    have h0 : ∀ i ∉ range e, v i = 0 := fun i hi => Function.extend_apply' w _ i hi
    have h1 : ∀ i, v (e i) = w i := he.extend_apply w _
    have h2 : ∀ i, p (e i) = z i := he.extend_apply z _
    refine ⟨(v,p),⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i
      by_cases hi : i ∈ range e
      · obtain ⟨j,rfl⟩ := hi
        exact (hw j).le.trans_eq (h1 j).symm
      · exact le_of_eq (h0 i hi).symm
    · exact (Fintype.sum_of_injective e he w v h0 fun i => (h1 i).symm).symm.trans h₁
    · intro i
      change p i ∈ S
      by_cases hi : i ∈ range e
      · obtain ⟨j,rfl⟩ := hi
        rw [h2]
        exact hz (mem_range_self _)
      · rw [show p i = x from Function.extend_apply' z _ i hi]
        exact hx
    · exact (Fintype.sum_of_injective e he (fun i => w i • z i) (fun i => v i • p i)
        (fun i hi => by simp only [h0 i hi,zero_smul]) (fun i => by simp only [h1,h2])).symm.trans hs
  · rintro _ ⟨p,ha,rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => ha.1.1 i) ha.1.2
      (fun i _ => subset_convexHull ℝ S (ha.2 i))

end CompactHull

end

/-! ### 05. The lifted variational proof of contact support -/

section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A maximum of the variance on the convex hull of the paraboloid lift
provides both the enclosing ball and a barycenter of its contact set. -/
theorem enclosing_contacts {K : Set E} (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ c : E, ∃ b : ℝ, 0 ≤ b ∧ (∀ x ∈ K, ‖x-c‖ ^ 2 ≤ b) ∧
      c ∈ convexHull ℝ {x ∈ K | ‖x-c‖ ^ 2 = b} := by
  classical
  let f : E → E × ℝ := fun x => (x,‖x‖ ^ 2)
  let A := convexHull ℝ (f '' K)
  let g : E × ℝ → ℝ := fun p => p.2 - ‖p.1‖ ^ 2
  have hc : IsCompact A := compact_hull (hk.image (by unfold f; fun_prop))
  have hm : ∀ x ∈ K, f x ∈ A := fun x hx => subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  obtain ⟨k,hk'⟩ := hne
  obtain ⟨⟨c,u⟩,hce,hmax⟩ := hc.exists_isMaxOn ⟨f k,hm k hk'⟩
    (show Continuous g by unfold g; fun_prop).continuousOn
  let b := u - ‖c‖ ^ 2
  have hb : 0 ≤ b := by
    have hh : ‖k‖ ^ 2 - ‖k‖ ^ 2 ≤ b := hmax (hm k hk')
    simpa using hh
  have hr : ∀ x ∈ K, ‖x-c‖ ^ 2 ≤ b := by
    intro x hx
    by_contra! hx'
    let L := ‖x-c‖ ^ 2
    have hl : 0 < L := hb.trans_lt hx'
    let t := (L-b) / (2*L)
    have ht : 0 < t := div_pos (sub_pos.mpr hx') (by positivity)
    have ht1 : t < 1 := (div_lt_one (by positivity : 0 < 2*L)).mpr (by linarith)
    have he : t*(2*L) = L-b := div_mul_cancel₀ _ (by positivity)
    have hmi := hmax ((convex_convexHull ℝ (f '' K)) (hm x hx) hce ht.le
      (sub_nonneg.mpr ht1.le) (by ring : t+(1-t) = 1))
    change t*‖x‖ ^ 2 + (1-t)*u - ‖t • x + (1-t) • c‖ ^ 2 ≤ b at hmi
    have hv : t*‖x‖ ^ 2 + (1-t)*u - ‖t • x + (1-t) • c‖ ^ 2 =
        b + t * ((1-t)*L-b) := by
      unfold L b
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real,
        norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,
        abs_of_pos (sub_pos.mpr ht1)]
      ring
    rw [hv] at hmi
    have hz : 0 < (1-t)*L-b := by linarith only [he, show b < L from hx']
    exact (lt_irrefl b) ((lt_add_of_pos_right b (mul_pos ht hz)).trans_le hmi)
  refine ⟨c,b,hb,hr,?_⟩
  obtain ⟨ι,fi,z,w,hz,_,hw,h₁,hs⟩ := eq_pos_convex_span_of_mem_convexHull hce
  have hf : ∑ i, w i • (z i).1 = c := by
    simpa only [Prod.fst_sum,Prod.smul_fst] using congrArg Prod.fst hs
  have hp : ∀ i, (z i).1 ∈ K ∧ (z i).2 = ‖(z i).1‖ ^ 2 := by
    intro i
    obtain ⟨x,hx,he⟩ := hz (mem_range_self i)
    rw [← he]
    exact ⟨hx,rfl⟩
  have hu : ∑ i, w i * ‖(z i).1‖ ^ 2 = u := by
    have hu' := congrArg Prod.snd hs
    simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,fun i => (hp i).2] at hu'
    exact hu'
  have hi : ∑ i, w i * ⟪(z i).1,c⟫ = ‖c‖ ^ 2 := by
    simp_rw [← real_inner_smul_left, ← sum_inner,hf,real_inner_self_eq_norm_sq]
  have heq : ∑ i, w i * ‖(z i).1-c‖ ^ 2 = ∑ i, w i * b := by
    calc
      _ = ∑ i, (w i * ‖(z i).1‖ ^ 2 - 2*(w i * ⟪(z i).1,c⟫) + w i * ‖c‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hu,← Finset.mul_sum,hi,
          ← Finset.sum_mul,← Finset.sum_mul,h₁]
        unfold b
        ring
  have hct := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
    mul_le_mul_of_nonneg_left (hr _ (hp i).1) (hw i).le)).mp heq
  rw [← hf]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) h₁ (fun i _ =>
    subset_convexHull ℝ _ ⟨(hp i).1,by rw [hf]; exact mul_left_cancel₀ (hw i).ne' (hct i (Finset.mem_univ _))⟩)

end

/-! ### 06. A separated pair of contacts from positive barycentric weights -/

section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem wide_pair {K : Set E} (hc : (0:E) ∈ convexHull ℝ {x ∈ K | ‖x‖ = 1}) :
    ∃ p ∈ K, ∃ q ∈ K, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
      1 ≤ (Module.finrank ℝ E : ℝ) * (-⟪p,q⟫) := by
  classical
  obtain ⟨ι,fi,z,w,hz,ha,hw,h₁,hs⟩ := eq_pos_convex_span_of_mem_convexHull hc
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at h₁
    exact zero_ne_one h₁
  obtain ⟨i,hi,him⟩ := Finset.univ.exists_max_image w hne
  obtain ⟨j,_,hjm⟩ := Finset.univ.exists_max_image (fun k => -⟪z k,z i⟫) hne
  have hzi := hz (mem_range_self i)
  have hzj := hz (mem_range_self j)
  refine ⟨z j,hzj.1,z i,hzi.1,hzj.2,hzi.2,?_⟩
  let a := -⟪z j,z i⟫
  have hw' : 1 ≤ ((Module.finrank ℝ E : ℝ) + 1)*w i := by
    have hw1 := Finset.sum_le_card_nsmul Finset.univ w _ him
    rw [h₁,nsmul_eq_mul,Finset.card_univ] at hw1
    apply hw1.trans
    apply mul_le_mul_of_nonneg_right _ (hw i).le
    exact_mod_cast card_affine ha
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ w k * (a + ⟪z k,z i⟫) := by
    intro k hk
    have h : -⟪z k,z i⟫ ≤ a := hjm k hk
    exact mul_nonneg (hw k).le (by linarith)
  have hsum := Finset.single_le_sum hnn hi
  have hi0 : ∑ k, w k * ⟪z k,z i⟫ = 0 := by
    simp_rw [← real_inner_smul_left,← sum_inner,hs,inner_zero_left]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hi0,h₁,
    real_inner_self_eq_norm_sq,hzi.2,one_pow,one_mul,mul_one,add_zero] at hsum
  have hp := hnn i hi
  rw [real_inner_self_eq_norm_sq,hzi.2,one_pow,mul_add,mul_one] at hp
  have ha0 : 0 ≤ a := hp.trans hsum
  change 1 ≤ (Module.finrank ℝ E : ℝ)*a
  linarith only [mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ)+1),
    mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ a+1)]

end

/-! ### 07. Closure and normalization at the enclosing ball -/

section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure BallData (K : Set E) (D : ℝ) : Prop where
  compact : IsCompact K
  bound : ∀ x ∈ K, ‖x‖ ≤ 1
  distance : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D
  pos : 0 < D
  two : D ≤ 2

/-- Normalize the closure. The contact witnesses need only belong to that closure. -/
theorem reduce_to_ball {n : ℕ} (hn : 0 < n)
    (finish : ∀ {K : Set E} {D : ℝ}, BallData K D →
      ∀ p ∈ K, ∀ q ∈ K, ‖p‖ = 1 → ‖q‖ = 1 →
      1 ≤ (Module.finrank ℝ E : ℝ)*(-⟪p,q⟫) → Covered n D K)
    {S : Set E} (hs : Bornology.IsBounded S) (hd : 0 < diam S) :
    PartitionBound n S := by
  classical
  have hk := hs.isCompact_closure
  have hc : 0 < diam (closure S) := by rwa [diam_closure]
  have hne : (closure S).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,diam_empty] at hc
    exact lt_irrefl _ hc
  obtain ⟨c,b,hb,hr,hcent⟩ := enclosing_contacts hk hne
  let R := Real.sqrt b
  have hr' : ∀ x ∈ closure S, ‖x-c‖ ≤ R := by
    intro x hx
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hr x hx)
  have h2 : diam S ≤ 2*R := by
    rw [← diam_closure]
    apply diam_le_of_forall_dist_le (show 0 ≤ 2*R by unfold R; positivity)
    intro x hx y hy
    apply (dist_triangle_right x y c).trans
    rw [dist_eq_norm,dist_eq_norm,two_mul]
    exact add_le_add (hr' x hx) (hr' y hy)
  have hp : 0 < R := by linarith
  let f : E → E := fun x => R⁻¹ • (x-c)
  let A := f '' (closure S)
  have hf : Continuous f := by unfold f; fun_prop
  have hdist : ∀ x y, dist (f x) (f y) = dist x y / R := by
    intro x y
    unfold f
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),dist_sub_right,
      div_eq_inv_mul]
  have ha : BallData A (diam S / R) := by
    refine ⟨hk.image hf,?_,?_,div_pos hd hp,(div_le_iff₀ hp).mpr h2⟩
    · rintro _ ⟨x,hx,rfl⟩
      unfold f
      rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,← div_eq_inv_mul,div_le_one hp]
      exact hr' x hx
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [hdist]
      apply div_le_div_of_nonneg_right _ hp.le
      rw [← diam_closure]
      exact dist_le_diam_of_mem hk.isBounded hx hy
  have hh : (0:E) ∈ convexHull ℝ {x ∈ A | ‖x‖ = 1} := by
    obtain ⟨ι,fi,z,w,hz,_,hw,h₁,hs'⟩ := eq_pos_convex_span_of_mem_convexHull hcent
    have he : ∑ i, w i • f (z i) = 0 := by
      calc
        _ = R⁻¹ • ∑ i, w i • (z i-c) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
        _ = 0 := by
          simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h₁,hs',
            one_smul,sub_self,smul_zero]
    suffices h : (∑ i, w i • f (z i)) ∈ convexHull ℝ {x ∈ A | ‖x‖ = 1} by rwa [he] at h
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) h₁
    intro i _
    have hzi := hz (mem_range_self i)
    refine subset_convexHull ℝ _ ⟨⟨z i,hzi.1,rfl⟩,?_⟩
    have heu : ‖z i-c‖ = R := by
      rw [← Real.sqrt_sq (norm_nonneg (z i-c)),hzi.2]
    unfold f
    rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,heu,inv_mul_cancel₀ hp.ne']
  obtain ⟨p,hp',q,hq,hp1,hq1,hw⟩ := wide_pair hh
  apply Covered.partition _ subset_closure hd hn
  apply (finish ha p hp' q hq hp1 hq1 hw).pull hk f hf (mapsTo_image _ _)
  intro x _ y _ h
  rw [hdist] at h
  exact (div_lt_div_iff_of_pos_right hp).mp h

end

/-! ### 08. Strict comparisons on compact sets under small perturbations -/

section
set_option maxHeartbeats 800000

section Persistence
variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- Uniformize a neighborhood of a compact fiber, with no exclusions at ties. -/
theorem persist {P : ℝ → X → Prop} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ p : ℝ × X in 𝓝 (0,x), P p.1 p.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, P t x := by
  classical
  have he : ∀ x ∈ K, ∃ u ∈ 𝓝 (0:ℝ), ∃ v ∈ 𝓝 x,
      u ×ˢ v ⊆ {p : ℝ × X | P p.1 p.2} :=
    fun x hx => mem_nhds_prod_iff.mp (h x hx)
  choose! u hu v hv hsub using he
  obtain ⟨I,hi,hcov⟩ := hk.elim_nhds_subcover v hv
  have he' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ I, t ∈ u i :=
    (eventually_all_finset I).mpr fun i hii => hu i (hi i hii)
  filter_upwards [he'] with t ht
  intro x hx
  obtain ⟨i,hx'⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨hii,hxi⟩ := mem_iUnion.mp hx'
  exact hsub i (hi i hii) (show (t,x) ∈ u i ×ˢ v i from ⟨ht i hii,hxi⟩)

theorem persist_closed {P : ℝ → X → Prop} (hk : IsCompact K)
    (hc : IsClosed {p : ℝ × X | P p.1 p.2}) (h : ∀ x ∈ K, ¬ P 0 x) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, ¬ P t x :=
  persist hk fun x hx => hc.isOpen_compl.mem_nhds (show (0,x) ∈ _ from h x hx)

theorem small_pos {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) : ∃ t, 0 < t ∧ P t :=
  (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 ∧ P t).exists
end Persistence

/-- Stability of safety under simultaneous relaxation of finitely many closed cuts. -/
theorem persist_safe {X : Type*} [MetricSpace X] {K : Set X} {D : ℝ}
    {P : ℝ → X → Prop} (hk : IsCompact K)
    (hc : IsClosed {p : ℝ × X | P p.1 p.2})
    (h : Safe D {x ∈ K | P 0 x}) :
    ∀ᶠ t in 𝓝 (0:ℝ), Safe D {x ∈ K | P t x} := by
  have hc' : IsClosed {p : ℝ × X × X | P p.1 p.2.1 ∧ P p.1 p.2.2 ∧ D ≤ dist p.2.1 p.2.2} :=
    (hc.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      ((hc.preimage (continuous_fst.prodMk continuous_snd.snd)).inter
      (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)))
  have he := persist_closed (P := fun t p => P t p.1 ∧ P t p.2 ∧ D ≤ dist p.1 p.2)
    (hk.prod hk) hc' (fun p hp hb => (not_le_of_gt (h _ ⟨hp.1,hb.1⟩ _ ⟨hp.2,hb.2.1⟩)) hb.2.2)
  filter_upwards [he] with t ht
  intro x hx y hy
  exact lt_of_not_ge fun hle => ht (x,y) ⟨hx.1,hy.1⟩ ⟨hx.2,hy.2,hle⟩

end

/-! ### 09. Two coordinates and their orthogonal complement -/

section
set_option maxHeartbeats 800000

/-- Real Euclidean space with its Euclidean norm. -/
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

section Split
variable {m : ℕ}

noncomputable def Z (x : V (m+2)) : ℝ := x 0
noncomputable def B (x : V (m+2)) : ℝ := x (0 : Fin (m+1)).succ
noncomputable def H (x : V (m+2)) : V m := (WithLp.equiv 2 _).symm (fun i : Fin m => x i.succ.succ)
noncomputable def join3 (z t : ℝ) (X : V m) : V (m+2) :=
  (WithLp.equiv 2 _).symm (Fin.cons (α := fun _ => ℝ) z (Fin.cons (α := fun _ => ℝ) t X))

@[simp] theorem Z_join (z t : ℝ) (X : V m) : Z (join3 z t X) = z := rfl
@[simp] theorem B_join (z t : ℝ) (X : V m) : B (join3 z t X) = t := rfl
@[simp] theorem H_join (z t : ℝ) (X : V m) : H (join3 z t X) = X := by
  apply PiLp.ext
  intro i
  change Fin.cons (α := fun _ => ℝ) z (Fin.cons (α := fun _ => ℝ) t X) i.succ.succ = X i
  simp

@[simp] theorem join_ZBH (x : V (m+2)) : join3 (Z x) (B x) (H x) = x := by
  apply PiLp.ext
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  change H (join3 (Z x) (B x) (H x)) k = _
  rw [H_join]
  rfl

@[fun_prop] theorem continuous_Z : Continuous (Z (m := m)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
@[fun_prop] theorem continuous_B : Continuous (B (m := m)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m+1)).succ).continuous
@[fun_prop] theorem continuous_H : Continuous (H (m := m)) :=
  (PiLp.continuous_equiv_symm 2 (fun _ : Fin m => ℝ)).comp (continuous_pi fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i.succ.succ).continuous)

theorem inner_V (x y : V m) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [RCLike.inner_apply,mul_comm]

theorem inner_split (x y : V (m+2)) :
    ⟪x,y⟫ = Z x * Z y + B x * B y + ⟪H x,H y⟫ := by
  rw [inner_V,inner_V,Fin.sum_univ_succ,Fin.sum_univ_succ,add_assoc (Z x * Z y)]
  rfl

theorem norm_split (x : V (m+2)) :
    ‖x‖ ^ 2 = Z x ^ 2 + B x ^ 2 + ‖H x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,inner_split,real_inner_self_eq_norm_sq,sq (Z x),sq (B x)]

theorem join_inner (z t : ℝ) (X : V m) (x : V (m+2)) :
    ⟪join3 z t X,x⟫ = z*Z x + t*B x + ⟪X,H x⟫ := by
  simp only [inner_split (join3 z t X) x,Z_join,B_join,H_join]

theorem join_norm (z t : ℝ) (X : V m) :
    ‖join3 z t X‖ ^ 2 = z ^ 2 + t ^ 2 + ‖X‖ ^ 2 := by
  rw [norm_split,Z_join,B_join,H_join]
end Split

/-- Two Householder reflections realize a prescribed two-vector Gram matrix. -/
theorem place_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p q v w : E} (hp : ‖p‖ = ‖v‖)
    (hq : ‖q‖ = ‖w‖) (hi : ⟪p,q⟫ = ⟪v,w⟫) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U p = v ∧ U q = w := by
  let F := (Submodule.span ℝ {p-v})ᗮ.reflection
  have hF : F p = v := Submodule.reflection_sub hp
  let G := (Submodule.span ℝ {F q-w})ᗮ.reflection
  have hG : G (F q) = w := Submodule.reflection_sub ((F.norm_map q).trans hq)
  have hv : v ∈ (Submodule.span ℝ {F q-w})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,← hi,
      ← hF,F.inner_map_map,sub_self]
  refine ⟨F.trans G,?_,hG⟩
  rw [LinearIsometryEquiv.trans_apply,hF]
  exact Submodule.reflection_mem_subspace_eq_self hv

end

/-! ### 10. Contact inequalities for every point of the ball -/

section
set_option maxHeartbeats 800000

/-- Here and below the parameter a in Frame denotes alpha, determined by D.
The shorter contact's parameter is s² - r². -/
structure Frame {m : ℕ} (K : Set (V (m+2))) (D a r s : ℝ) : Prop extends BallData K D where
  apos : 0 < a
  alt : a < 1
  rpos : 0 < r
  spos : 0 < s
  unit : r^2+s^2 = 1
  diam_sq : D^2 = 2+2*a
  plus : join3 r s (0 : V m) ∈ K
  minus : join3 r (-s) (0 : V m) ∈ K

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

noncomputable def slack (x : V m) := (1-‖x‖^2)/2
noncomputable def sep (a : ℝ) (x y : V (m+2)) :=
  gap a (Z x) |B x| (slack x) (Z y) |B y| (slack y)

@[fun_prop] theorem continuous_slack : Continuous (slack (m := m)) := by
  unfold slack
  fun_prop
@[fun_prop] theorem continuous_sep (a : ℝ) :
    Continuous (fun p : V (m+2) × V (m+2) => sep a p.1 p.2) := by
  unfold sep gap
  fun_prop

theorem sep_swap (a : ℝ) (x y : V (m+2)) : sep a x y = sep a y x := gap_swap _ _ _ _ _ _ _

theorem slack_split (x : V (m+2)) :
    2*slack x + Z x ^ 2 + |B x| ^ 2 + ‖H x‖ ^ 2 = 1 := by
  unfold slack
  rw [norm_split,sq_abs]
  ring

namespace Frame
variable (F : Frame K D a r s)
include F

theorem nonneg {x} (hx : x ∈ K) : 0 ≤ slack x := by
  unfold slack
  nlinarith only [F.bound x hx,norm_nonneg x]

theorem dot_bound {x y} (hx : x ∈ K) (hy : y ∈ K) :
    0 ≤ a + slack x + slack y + ⟪x,y⟫ := by
  have hd := pow_le_pow_left₀ dist_nonneg (F.distance x hx y hy) 2
  rw [dist_eq_norm,norm_sub_sq_real,F.diam_sq] at hd
  unfold slack
  linarith only [hd]

theorem from_contact {x} (hx : x ∈ K) :
    s*|B x| ≤ a + r*Z x + slack x := by
  have hp := F.dot_bound F.plus hx
  have hm := F.dot_bound F.minus hx
  have h1 : slack (join3 r s (0 : V m)) = 0 := by
    simp [slack,join_norm,F.unit]
  have h2 : slack (join3 r (-s) (0 : V m)) = 0 := by
    simp [slack,join_norm,F.unit]
  rw [h1,join_inner,inner_zero_left] at hp
  rw [h2,join_inner,inner_zero_left] at hm
  rcases le_total 0 (B x) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hm]
  · rw [abs_of_nonpos h]
    linarith only [hp]

theorem dist_gap (x y : V (m+2)) :
    (D^2 - dist x y ^ 2)/2 =
      a + slack x + slack y + Z x*Z y + B x*B y + ⟪H x,H y⟫ := by
  unfold slack
  rw [dist_eq_norm,norm_sub_sq_real,inner_split,F.diam_sq]
  ring

theorem lower (x y : V (m+2)) :
    sep a x y + ⟪H x,H y⟫ ≤ (D^2 - dist x y ^ 2)/2 := by
  rw [F.dist_gap]
  unfold sep gap
  have h := neg_abs_le (B x * B y)
  rw [abs_mul] at h
  linarith only [h]

theorem strict {x y : V (m+2)} (h : 0 < sep a x y + ⟪H x,H y⟫) : dist x y < D := by
  have hn := h.trans_le (F.lower x y)
  nlinarith only [hn,dist_nonneg (x := x) (y := y),F.pos]

theorem cross {x y} (hx : x ∈ K) (hy : y ∈ K)
    (h : sep a x y = 0) (ht : B x = 0) : 0 ≤ ⟪H x,H y⟫ := by
  have hd := F.dot_bound hx hy
  rw [inner_split,ht] at hd
  unfold sep gap at h
  rw [ht,abs_zero] at h
  linarith only [hd,h]

end Frame

end

/-! ### 11. Spherical caps and the strict diameter test -/

section
set_option maxHeartbeats 800000

theorem Covered.attach {E : Type*} [MetricSpace E] {S K : Set E} {D c : ℝ}
    {m n : ℕ} (f : E → ℝ) (sub : S ⊆ K)
    (cap : Covered n D {x ∈ K | c ≤ f x})
    (main : Covered m D {x ∈ S | f x ≤ c}) : Covered (m+n) D S := by
  apply (main.union cap).mono le_rfl
  intro x hx
  rcases le_total (f x) c with h|h
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr ⟨sub hx,h⟩

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

namespace Frame
variable (F : Frame K D a r s) {T : ℝ}
include F

/-- The normal need not be a unit vector. This includes the tilted top cap. -/
theorem cap (ht : 0 ≤ T) (he : T^2 = (1-a)/2) (w : V (m+2)) {c : ℝ}
    (hc : T*‖w‖ < c) : Covered 1 D {x ∈ K | c ≤ ⟪w,x⟫} := by
  refine Covered.one (F.compact.inter_right (show IsClosed {x | c ≤ ⟪w,x⟫} from
    isClosed_le continuous_const (continuous_const.inner continuous_id))) ?_
  intro x hx y hy
  have h := (le_abs_self ⟪w,x+y⟫).trans (abs_real_inner_le_norm w (x+y))
  rw [inner_add_right] at h
  have h2 : 2*T < ‖x+y‖ := lt_of_mul_lt_mul_left
    (by linarith only [hc,hx.2,hy.2,h] : ‖w‖*(2*T) < ‖w‖*‖x+y‖) (norm_nonneg w)
  have hu := (sq_lt_sq₀ (by positivity) (norm_nonneg (x+y))).mpr h2
  have hx' := (sq_le_sq₀ (norm_nonneg x) zero_le_one).mpr (F.bound x hx.1)
  have hy' := (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr (F.bound y hy.1)
  apply (sq_lt_sq₀ dist_nonneg F.pos.le).mp
  rw [dist_eq_norm,norm_sub_sq_real,F.diam_sq]
  rw [norm_add_sq_real] at hu
  linarith only [hu,hx',hy',he]

theorem top (ht : 0 ≤ T) (he : T^2 = (1-a)/2) {c : ℝ} (hc : T < c) :
    Covered 1 D {x ∈ K | c ≤ Z x} := by
  let w := join3 1 0 (0 : V m)
  have hn : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by simp [w,join_norm]
    nlinarith only [h,norm_nonneg w]
  simpa only [w,join_inner,one_mul,zero_mul,inner_zero_left,add_zero] using
    F.cap ht he w (show T*‖w‖ < c by rwa [hn,mul_one])

theorem sides (ht : 0 ≤ T) (he : T^2 = (1-a)/2) {u v b c : ℝ}
    (hb : 0 ≤ b) (h : u^2+v^2 = b^2) (hc : T*b < c) :
    Covered 2 D {x ∈ K | c ≤ u*Z x+v*|B x|} := by
  have both : ∀ t : ℝ, t^2 = v^2 → Covered 1 D {x ∈ K | c ≤ u*Z x + t*B x} := by
    intro t htv
    let w := join3 u t (0 : V m)
    have hn : ‖w‖ = b := by
      have h' : ‖w‖ ^ 2 = b^2 := by simp [w,join_norm,htv,h]
      nlinarith only [h',hb,norm_nonneg w]
    simpa only [w,join_inner,inner_zero_left,add_zero] using
      F.cap ht he w (show T*‖w‖ < c by rwa [hn])
  apply ((both v rfl).union (both (-v) (neg_sq _))).mono le_rfl
  intro x hx
  rcases le_total 0 (B x) with h|h
  · exact Or.inl ⟨hx.1,by simpa only [abs_of_nonneg h] using hx.2⟩
  · exact Or.inr ⟨hx.1,by simpa only [abs_of_nonpos h,mul_neg,neg_mul] using hx.2⟩

theorem axial_sides (ht : 0 ≤ T) (he : T^2 = (1-a)/2) {c : ℝ} (hc : T < c) :
    Covered 2 D {x ∈ K | c ≤ |B x|} := by
  simpa only [zero_mul,zero_add,one_mul] using F.sides ht he
    (u := 0) (v := 1) (b := 1) zero_le_one (by norm_num) (show T*1 < c by simpa)

end Frame

end

/-! ### 12. Antipodal endpoints and tied scores -/

section
set_option maxHeartbeats 800000

section Antipodes
variable {d : ℕ}

/-- An affine-simplex score system, including the constant zero score. -/
noncomputable def score (i : Option (Fin d)) (x : V d) : ℝ :=
  Option.elim i 0 (fun j => x j)

theorem score_continuous (i : Option (Fin d)) : Continuous (score i) := by
  cases i with
  | none => exact continuous_const
  | some j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem antipodes {K : Set (V d)} {D : ℝ} (h : BallData K D) (he : D = 2) :
    Covered (d+1) D K := by
  classical
  let C := fun i : Option (Fin d) => {x ∈ K | ∀ j, score j x ≤ score i x}
  apply Covered.build (ι := Option (Fin d)) (by simp) C
  · intro i
    have hc : IsClosed {x | ∀ j, score j x ≤ score i x} := by
      simp_rw [setOf_forall]
      exact isClosed_iInter fun j => isClosed_le (score_continuous j) (score_continuous i)
    refine ⟨h.compact.inter_right hc,?_⟩
    intro x hx y hy
    by_contra! ht
    have hx' := (sq_le_sq₀ (norm_nonneg x) zero_le_one).mpr (h.bound x hx.1)
    have hy' := (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr (h.bound y hy.1)
    have h2 := (sq_le_sq₀ h.pos.le dist_nonneg).mpr ht
    rw [he,dist_eq_norm,norm_sub_sq_real] at h2
    have hn : ‖x+y‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real]
      linarith only [hx',hy',h2]
    have hs : x+y = 0 := norm_eq_zero.mp (by nlinarith only [hn,norm_nonneg (x+y)])
    have hneg : ∀ j, score j y = -score j x := by
      rw [eq_neg_of_add_eq_zero_right hs]
      intro j
      cases j with
      | none => exact (neg_zero : -(0:ℝ) = 0).symm
      | some j => rfl
    have hsc : ∀ j, score j x = score i x := by
      intro j
      have hle := hy.2 j
      rw [hneg,hneg,neg_le_neg_iff] at hle
      exact le_antisymm (hx.2 j) hle
    have hzero : x = 0 := by
      apply PiLp.ext
      intro j
      exact (hsc (some j)).trans (hsc none).symm
    rw [hzero,zero_add] at hs
    rw [hzero,hs,dist_self] at ht
    exact (not_le_of_gt h.pos) ht
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => score j x) Finset.univ_nonempty
    exact ⟨i,hx,fun j => hi j (Finset.mem_univ _)⟩
end Antipodes

end

/-! ### 13. Closed horizontal cones -/

section
set_option maxHeartbeats 800000

/-- A cover by closed nonobtuse cones. Convexity of the individual cells
is unnecessary, and all labels meeting a boundary are retained. -/
structure Fan (m : ℕ) (ι : Type*) where
  cell : ι → Set (V m)
  closed : ∀ i, IsClosed (cell i)
  covers : ∀ x, ∃ i, x ∈ cell i
  scale : ∀ i, ∀ x ∈ cell i, ∀ t : ℝ, 0 ≤ t → t • x ∈ cell i
  acute : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, 0 ≤ ⟪x,y⟫

namespace Fan
variable {m : ℕ} {ι : Type*} [Fintype ι] (C : Fan m ι)

theorem restrict {E : Type*} [MetricSpace E] {A : Set E} {D : ℝ}
    (ha : IsCompact A) (f : E → V m) (hf : Continuous f)
    (h : ∀ i, ∀ x ∈ A, f x ∈ C.cell i → ∀ y ∈ A, f y ∈ C.cell i → dist x y < D) :
    Covered (Fintype.card ι) D A := by
  refine Covered.build le_rfl (fun i => A ∩ f ⁻¹' C.cell i) (fun i =>
    ⟨ha.inter_right ((C.closed i).preimage hf),?_⟩) ?_
  · exact fun x hx y hy => h i x hx.1 hx.2 y hy.1 hy.2
  · intro x hx
    obtain ⟨i,hi⟩ := C.covers (f x)
    exact ⟨i,hx,hi⟩

noncomputable def rotate (U : V m ≃ₗᵢ[ℝ] V m) : Fan m ι where
  cell i := U.symm ⁻¹' C.cell i
  closed i := (C.closed i).preimage U.symm.continuous
  covers x := C.covers (U.symm x)
  scale i x hx t ht := by
    change U.symm (t • x) ∈ C.cell i
    rw [map_smul]
    exact C.scale i _ hx t ht
  acute i x hx y hy := by
    rw [← U.symm.inner_map_map x y]
    exact C.acute i _ hx _ hy

end Fan

end

/-! ## III. The three-cap case in Section 2 -/

/-! ### 14. The core on both sides of one third -/

section
set_option maxHeartbeats 800000

theorem clip_bound {a r s u v z t : ℝ}
    (a0 : 0 < a) (r0 : 0 < r) (s0 : 0 < s) (u0 : 0 ≤ u) (v0 : 0 < v)
    (hm : a+r*u < s*v) (z0 : 0 ≤ z) (t0 : 0 ≤ t) (hd : u*z+v*t ≤ u^2+v^2) :
    0 ≤ min t ((a+r*z)/s) ∧ s*min t ((a+r*z)/s) ≤ a+r*z ∧
      min t ((a+r*z)/s) ≤ v := by
  have hl := min_le_right t ((a+r*z)/s)
  refine ⟨le_min t0 (by positivity),by rw [mul_comm]; exact (le_div_iff₀ s0).mp hl,?_⟩
  rcases le_total z u with h|h
  · exact hl.trans ((div_le_iff₀ s0).mpr (by linarith only [hm,mul_le_mul_of_nonneg_left h r0.le]))
  · apply (min_le_left _ _).trans
    exact le_of_mul_le_mul_left (by linarith only [hd,mul_le_mul_of_nonneg_left h u0] :
      v*t ≤ v*v) v0

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

namespace Frame
variable (F : Frame K D a r s)
include F

theorem small_core {u v : ℝ} (lo : 1/8 ≤ a) (hi : a ≤ 1/3)
    (r2 : r^2 ≤ 7/16) (sm : 3/4 ≤ s)
    (u0 : 0 ≤ u) (v0 : 0 < v) (hu : u^2 = (1-3*a)/4) (hv : v^2 = (1+a)/4)
    {x y} (hx : x ∈ K) (hy : y ∈ K) (zx : Z x < r) (zy : Z y < r)
    (dx : u*Z x+v*|B x| ≤ (1-a)/2) (dy : u*Z y+v*|B y| ≤ (1-a)/2) :
    0 < sep a x y := by
  have hm := side_margin lo hi r2 sm v0.le hu hv
  have vs : v < s := by nlinarith only [hv,hi,sm,v0]
  have st : ∀ p ∈ K, u*Z p+v*|B p| ≤ (1-a)/2 → |B p| < s := by
    intro p hp hd
    apply no_large_t lo hi F.rpos r2 sm u0 v0.le hu hv hd (F.from_contact hp)
    linarith only [slack_split p,sq_nonneg ‖H p‖]
  have tx := st _ hx dx
  have ty := st _ hy dy
  rcases lt_or_ge (Z x) 0 with nx|nx
  · exact gap_neg (F.from_contact hx) (abs_nonneg _) (F.nonneg hy) ty.le zy nx
  rcases lt_or_ge (Z y) 0 with ny|ny
  · rw [sep_swap]
    exact gap_neg (F.from_contact hy) (abs_nonneg _) (F.nonneg hx) tx.le zx ny
  have he : (1-a)/2 = u^2+v^2 := by linarith only [hu,hv]
  rw [he] at dx dy
  obtain ⟨f0,sf,fv⟩ := clip_bound F.apos F.rpos F.spos u0 v0 hm nx (abs_nonneg _) dx
  obtain ⟨g0,sg,gv⟩ := clip_bound F.apos F.rpos F.spos u0 v0 hm ny (abs_nonneg _) dy
  apply lt_of_lt_of_le _ (gap_clip F.spos (abs_nonneg _) tx.le ty.le
    (F.nonneg hx) (F.nonneg hy) (add_nonneg F.apos.le (mul_nonneg F.rpos.le nx))
    (F.from_contact hx) (F.from_contact hy))
  exact sub_pos.mpr (core_pos F.apos u0 v0 vs hm (by linarith only [hv,hu])
    nx ny f0 g0 sf sg fv gv)

theorem large_core {T : ℝ} (hi : 1/3 < a) (ht : T^2 = (1-a)/2)
    (ts : T < s) {x y} (hx : x ∈ K) (hy : y ∈ K) (zx : Z x < r) (zy : Z y < r)
    (dx : |B x| ≤ T) (dy : |B y| ≤ T) : 0 < sep a x y := by
  rcases lt_or_ge (Z x) 0 with nx|nx
  · exact gap_neg (F.from_contact hx) (abs_nonneg _) (F.nonneg hy)
      (dy.trans ts.le) zy nx
  rcases lt_or_ge (Z y) 0 with ny|ny
  · rw [sep_swap]
    exact gap_neg (F.from_contact hy) (abs_nonneg _) (F.nonneg hx)
      (dx.trans ts.le) zx ny
  have hl := mul_le_mul dx dy (abs_nonneg _) ((abs_nonneg _).trans dx)
  unfold sep gap
  linarith only [mul_nonneg nx ny,hi,ht,hl,F.nonneg hx,F.nonneg hy]
end Frame

end

/-! ### 15. Three caps for a shorter contact pair -/

section
set_option maxHeartbeats 800000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

namespace Frame
variable {ι : Type*} [Fintype ι] (F : Frame K D a r s) (C : Fan m ι)
include F C

/-- Relax all three cuts at once. The compact set for this argument consists of
all pairs of points, so no density or generic-position hypothesis is used. -/
theorem short_apply {T u v b : ℝ} (ht : 0 ≤ T) (he : T^2 = (1-a)/2)
    (hb : 0 ≤ b) (hn : u^2+v^2 = b^2)
    (h : ∀ x ∈ K, ∀ y ∈ K, Z x ≤ T → Z y ≤ T →
      u*Z x+v*|B x| ≤ T*b → u*Z y+v*|B y| ≤ T*b → 0 < sep a x y) :
    Covered (Fintype.card ι + 3) D K := by
  let f := fun x : V (m+2) => u*Z x+v*|B x|
  have hf : Continuous f := by unfold f; fun_prop
  let bad := fun (t : ℝ) (p : V (m+2) × V (m+2)) =>
    Z p.1 ≤ T+t ∧ Z p.2 ≤ T+t ∧ f p.1 ≤ T*b+t ∧ f p.2 ≤ T*b+t ∧ sep a p.1 p.2 ≤ 0
  have hc : IsClosed {p : ℝ × V (m+2) × V (m+2) | bad p.1 p.2} := by
    exact (isClosed_le (continuous_Z.comp continuous_snd.fst)
      (continuous_const.add continuous_fst)).inter
      ((isClosed_le (continuous_Z.comp continuous_snd.snd)
        (continuous_const.add continuous_fst)).inter
      ((isClosed_le (hf.comp continuous_snd.fst) (continuous_const.add continuous_fst)).inter
      ((isClosed_le (hf.comp continuous_snd.snd) (continuous_const.add continuous_fst)).inter
      (isClosed_le ((continuous_sep a).comp continuous_snd) continuous_const))))
  have h0 : ∀ p ∈ K ×ˢ K, ¬ bad 0 p := by
    intro p hp hbad
    simp only [bad,add_zero] at hbad
    obtain ⟨h1,h2,h3,h4,h5⟩ := hbad
    exact (not_le_of_gt (h _ hp.1 _ hp.2 h1 h2 h3 h4)) h5
  obtain ⟨δ,hδ,hgood⟩ := small_pos (persist_closed (P := bad) (F.compact.prod F.compact) hc h0)
  refine Covered.attach (m := Fintype.card ι + 1) (n := 2) f (Subset.refl K) (F.sides ht he hb hn (lt_add_of_pos_right (T*b) hδ)) ?_
  refine Covered.attach (K := K) (m := Fintype.card ι) (n := 1) Z (fun _ hx => hx.1) (F.top ht he (lt_add_of_pos_right T hδ)) ?_
  have hc' : IsCompact {x ∈ {x ∈ K | f x ≤ T*b+δ} | Z x ≤ T+δ} :=
    (F.compact.inter_right (isClosed_le hf continuous_const)).inter_right
      (isClosed_le continuous_Z continuous_const)
  apply C.restrict hc' H continuous_H
  intro i x hx hx' y hy hy'
  have hxy : 0 < sep a x y := lt_of_not_ge fun hle =>
    hgood (x,y) ⟨hx.1.1,hy.1.1⟩ ⟨hx.2,hy.2,hx.1.2,hy.1.2,hle⟩
  exact F.strict (add_pos_of_pos_of_nonneg hxy (C.acute i _ hx' _ hy'))

/-- This is the only geometric branch requiring the lower bound 1/8. -/
theorem shorter (hlo : 1/8 ≤ s^2-r^2) (ha : s^2-r^2 < a) :
    Covered (Fintype.card ι + 3) D K := by
  let T := Real.sqrt ((1-a)/2)
  have ht : 0 < T := Real.sqrt_pos_of_pos (by linarith only [F.alt])
  have he : T^2 = (1-a)/2 := Real.sq_sqrt (by linarith only [F.alt])
  have hr : T < r := by nlinarith only [F.rpos,he,ha,F.unit]
  have sm : 3/4 ≤ s := by nlinarith only [F.spos,hlo,F.unit]
  rcases le_or_gt a (1/3) with hi|hi
  · let u := Real.sqrt ((1-3*a)/4)
    let v := Real.sqrt ((1+a)/4)
    have hu : u^2 = (1-3*a)/4 := Real.sq_sqrt (by linarith only [hi])
    have hv : v^2 = (1+a)/4 := Real.sq_sqrt (by linarith only [F.apos])
    have v0 : 0 < v := Real.sqrt_pos_of_pos (by linarith only [F.apos])
    refine F.short_apply C ht.le he (u := u) (v := v) ht.le (by linarith only [he,hu,hv]) ?_
    intro x hx y hy zx zy dx dy
    rw [← sq,he] at dx dy
    exact F.small_core (hlo.trans ha.le) hi (by linarith only [hlo,F.unit]) sm
      (Real.sqrt_nonneg _) v0 hu hv hx hy (zx.trans_lt hr) (zy.trans_lt hr) dx dy
  · refine F.short_apply C ht.le he (u := 0) (v := 1) (b := 1) zero_le_one (by norm_num) ?_
    intro x hx y hy zx zy dx dy
    simp only [zero_mul,zero_add,one_mul,mul_one] at dx dy
    exact F.large_core hi he (by nlinarith only [he,hi,sm]) hx hy
      (zx.trans_lt hr) (zy.trans_lt hr) dx dy
end Frame

end

/-! ## IV. Equality, finite generation and rotation in Sections 3 and 6 -/

/-! ### 16. The equality analysis below the cut -/

section
set_option maxHeartbeats 800000

theorem tight_end {a r s z t d w b e : ℝ} (cap : s*t ≤ a+r*z+d)
    (t0 : 0 ≤ t) (bs : b < s) (e0 : 0 ≤ e) (wr : w = r)
    (h : gap a z t d w b e ≤ 0) :
    t = 0 ∧ d = -a-r*z ∧ e = 0 := by
  subst w
  have hn := (gap_master cap).trans h
  have ht : t = 0 := by
    by_contra he
    linarith only [hn,e0,mul_pos (sub_pos.mpr bs) (lt_of_le_of_ne t0 (Ne.symm he))]
  subst t
  unfold gap at h
  exact ⟨rfl,by linarith only [cap,h,e0],by linarith only [cap,h,e0]⟩

theorem tight_below {a r s z t d w b e : ℝ}
    (a0 : 0 < a) (r0 : 0 < r) (s0 : 0 < s) (sa : s^2 = a+r^2)
    (ht : s*t ≤ a+r*z+d) (hb : s*b ≤ a+r*w+e)
    (t0 : 0 ≤ t) (b0 : 0 ≤ b) (ts : t ≤ s) (bs : b ≤ s)
    (d0 : 0 ≤ d) (e0 : 0 ≤ e) (zr : z < r) (wr : w < r) :
    0 < gap a z t d w b e := by
  rcases lt_or_ge z 0 with hz|hz
  · exact gap_neg ht t0 e0 bs wr hz
  rcases lt_or_ge w 0 with hw|hw
  · rw [gap_swap]
    exact gap_neg hb b0 d0 ts zr hw
  have hy : 0 ≤ a+r*z := by positivity
  have hx : 0 ≤ a+r*w := by positivity
  apply lt_of_lt_of_le _ (gap_clip s0 t0 ts bs d0 e0 hy ht hb)
  apply sub_pos.mpr
  apply lt_of_le_of_lt (mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (le_min b0 (div_nonneg hx s0.le)) (div_nonneg hy s0.le))
  rw [div_mul_div_comm, ← sq,div_lt_iff₀ (by positivity : 0 < s^2),sa]
  linarith only [mul_pos a0 (mul_pos (sub_pos.mpr zr) (sub_pos.mpr wr))]

end

/-! ### 17. Low and high families at a diameter pair -/

section
set_option maxHeartbeats 800000

structure Tight {m : ℕ} (K : Set (V (m+2))) (D a r s : ℝ) : Prop
    extends Frame K D a r s where
  eqn : s^2 = a+r^2

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

noncomputable def Low (a r : ℝ) (x : V (m+2)) : Prop := B x = 0 ∧ slack x = -a-r*Z x
noncomputable def High (r : ℝ) (x : V (m+2)) : Prop := Z x = r ∧ slack x = 0

theorem low_high_sep {x y : V (m+2)} (hl : Low a r x) (hh : High r y) :
    sep a x y = 0 := by
  unfold sep gap
  rw [hl.1,abs_zero,hl.2,hh.1,hh.2]
  ring

namespace Tight
variable (F : Tight K D a r s)
include F

theorem radius : r^2 = (1-a)/2 := by linarith only [F.eqn,F.unit]

theorem lt_s : r < s := by nlinarith only [F.eqn,F.spos,F.apos]

theorem cylinder {x} (hx : x ∈ K) :
    (Z x-r)^2 + (s+|B x|)^2 + ‖H x‖^2 ≤ 4*s^2 := by
  linarith only [F.from_contact hx,slack_split x,F.unit,F.eqn]

theorem side_le {x} (hx : x ∈ K) : |B x| ≤ s := by
  have hn : (s+|B x|)^2 ≤ (2*s)^2 := by
    linarith only [F.cylinder hx,sq_nonneg (Z x-r),sq_nonneg ‖H x‖]
  have := (sq_le_sq₀ (add_nonneg F.spos.le (abs_nonneg _))
    (mul_nonneg (by norm_num) F.spos.le)).mp hn
  linarith only [this]

theorem side_eq {x} (hx : x ∈ K) (h : s ≤ |B x|) : Z x = r ∧ H x = 0 := by
  have he := le_antisymm (F.side_le hx) h
  have h' := F.cylinder hx
  rw [he] at h'
  constructor
  · nlinarith only [h',sq_nonneg ‖H x‖]
  · exact norm_eq_zero.mp (by nlinarith only [h',sq_nonneg (Z x-r)])

theorem high_ne {x : V (m+2)} (hh : High r x) (ht : |B x| < s) : H x ≠ 0 := by
  intro h
  have h' := slack_split x
  rw [hh.1,hh.2,h,norm_zero] at h'
  linarith only [h',F.unit,(sq_lt_sq₀ (abs_nonneg _) F.spos.le).mpr ht]

theorem low_neg {x} (hx : x ∈ K) (hl : Low a r x) : Z x < 0 := by
  by_contra! h
  linarith only [F.nonneg hx,hl.2,F.apos,mul_nonneg F.rpos.le h]

theorem classify {x y} (hx : x ∈ K) (hy : y ∈ K) (zx : Z x ≤ r) (zy : Z y ≤ r)
    (tx : |B x| < s) (ty : |B y| < s) (h : sep a x y ≤ 0) :
    (Low a r x ∧ High r y) ∨ (Low a r y ∧ High r x) := by
  rcases zy.eq_or_lt with he|he
  · obtain ⟨h₁,h₂,h₃⟩ := tight_end (F.from_contact hx) (abs_nonneg _) ty
      (F.nonneg hy) he h
    exact Or.inl ⟨⟨abs_eq_zero.mp h₁,h₂⟩,he,h₃⟩
  rcases zx.eq_or_lt with hz|hz
  · rw [sep_swap] at h
    obtain ⟨h₁,h₂,h₃⟩ := tight_end (F.from_contact hy) (abs_nonneg _) tx
      (F.nonneg hx) hz h
    exact Or.inr ⟨⟨abs_eq_zero.mp h₁,h₂⟩,hz,h₃⟩
  exact False.elim ((not_le_of_gt (tight_below F.apos F.rpos F.spos F.eqn
    (F.from_contact hx) (F.from_contact hy) (abs_nonneg _) (abs_nonneg _)
    tx.le ty.le (F.nonneg hx) (F.nonneg hy) hz he)) h)

theorem low_high {x y} (hx : x ∈ K) (hy : y ∈ K) (hl : Low a r x) (hh : High r y) :
    0 ≤ ⟪H x,H y⟫ := F.cross hx hy (low_high_sep hl hh) hl.1

end Tight

end

/-! ### 18. A finite basis sum and a positive direction -/

section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of a basis selected from U tests simultaneous orthogonality
against every vector whose products with U are nonnegative. -/
theorem basis_sum (U : Set E) : ∃ w ∈ Submodule.span ℝ U, ∀ y : E,
    (∀ u ∈ U, 0 ≤ ⟪u,y⟫) →
    0 ≤ ⟪w,y⟫ ∧ (⟪w,y⟫ = 0 → y ∈ (Submodule.span ℝ U)ᗮ) := by
  classical
  obtain ⟨A,hA,hs,hli⟩ := exists_linearIndependent ℝ U
  letI : Finite A := hli.finite
  letI : Fintype A := Fintype.ofFinite A
  refine ⟨∑ x : A, (x:E), Submodule.sum_mem _ (fun i _ => Submodule.subset_span
    (hA i.property)),?_⟩
  intro y hy
  rw [sum_inner]
  have hh : ∀ x : A, ∀ _ : x ∈ Finset.univ, 0 ≤ ⟪(x:E),y⟫ :=
    fun x _ => hy x (hA x.property)
  refine ⟨Finset.sum_nonneg hh,fun he => ?_⟩
  rw [← hs,Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    let i : A := ⟨u,hu⟩
    exact le_antisymm ((Finset.single_le_sum hh (Finset.mem_univ i)).trans_eq he)
      (hy u (hA hu))
  | zero => exact inner_zero_left _
  | add x z _ _ hx hz => rw [inner_add_left,hx,hz,add_zero]
  | smul a x _ hx => rw [real_inner_smul_left,hx,mul_zero]

omit [FiniteDimensional ℝ E] in
theorem orthogonal_self {x : E} {W : Submodule ℝ E} (hx : x ∈ W) (hv : x ∈ Wᗮ) :
    x = 0 := by
  have he := (W.mem_orthogonal x).mp hv x hx
  exact inner_self_eq_zero.mp he

theorem positive_axis {U : Set E} (hu : ∃ x ∈ U, x ≠ 0)
    (h : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ ⟪x,y⟫) :
    ∃ k : E, ‖k‖ = 1 ∧ ∀ y ∈ U, y ≠ 0 → 0 < ⟪k,y⟫ := by
  obtain ⟨w,_,hw⟩ := basis_sum U
  have ha : ∀ y ∈ U, y ≠ 0 → 0 < ⟪w,y⟫ := by
    intro y hy hn
    obtain ⟨hp,hz⟩ := hw y (fun x hx => h x hx y hy)
    exact hp.lt_of_ne (fun he => hn (orthogonal_self (Submodule.subset_span hy) (hz he.symm)))
  obtain ⟨x,hx,hx'⟩ := hu
  have hn : w ≠ 0 := by
    intro he
    have := ha x hx hx'
    rw [he,inner_zero_left] at this
    exact lt_irrefl _ this
  have hpos := norm_pos_iff.mpr hn
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul_of_nonneg (inv_pos.mpr hpos).le,inv_mul_cancel₀ hpos.ne']
  · intro y hy hn'
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hpos) (ha y hy hn')

end

/-! ### 19. Small rotations as products of line reflections -/

section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A small rotation, written as two line reflections. No measure on
the orthogonal group is needed. -/
noncomputable def swivel (u w : E) (t : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {u}).reflection.trans
    (Submodule.span ℝ {u + t • w}).reflection

noncomputable def coeff (u x : E) : ℝ := 2 * (⟪u,x⟫ / ‖u‖^2)

theorem reflect_line (u x : E) :
    (Submodule.span ℝ {u}).reflection x = coeff u x • u - x := by
  rw [Submodule.reflection_singleton_apply,two_nsmul]
  unfold coeff
  rw [two_mul,add_smul]
  rfl

@[simp] theorem swivel_zero (u w x : E) : swivel u w 0 x = x := by
  simp only [swivel,LinearIsometryEquiv.trans_apply,zero_smul,add_zero,
    Submodule.reflection_reflection]

theorem swivel_form (u w x : E) (t : ℝ) :
    ∃ b c : ℝ, swivel u w t x = x + b • u + c • w := by
  let y := (Submodule.span ℝ {u}).reflection x
  refine ⟨coeff (u+t • w) y - coeff u x,coeff (u+t • w) y*t,?_⟩
  unfold swivel
  rw [LinearIsometryEquiv.trans_apply,reflect_line (u+t • w)]
  change coeff (u+t • w) y • (u+t • w) - _ = _
  rw [reflect_line u x,smul_add,sub_smul,mul_smul]
  abel

theorem swivel_moves (u w : E) (t : ℝ) :
    swivel u w t u = (coeff (u+t • w) u - 1) • u + (coeff (u+t • w) u*t) • w := by
  have h : (Submodule.span ℝ {u}).reflection u = u :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  unfold swivel
  rw [LinearIsometryEquiv.trans_apply,h,reflect_line,smul_add,sub_smul,one_smul,mul_smul]
  abel

theorem coeff_large {u : E} (hu : u ≠ 0) (w : E) :
    ∀ᶠ t in 𝓝 (0:ℝ), 1 < coeff (u+t • w) u := by
  have hn : ‖u‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have hc : ContinuousAt (fun t : ℝ => coeff (u+t • w) u) 0 := by
    unfold coeff
    have h0 : ‖u+(0:ℝ) • w‖^2 ≠ 0 := by simpa using hn
    fun_prop (disch := assumption)
  apply continuousAt_const.eventually_lt hc
  simp only [zero_smul,add_zero,coeff,real_inner_self_eq_norm_sq,div_self hn,mul_one]
  norm_num

/-- Joint continuity is needed only at the unperturbed rotation. -/
theorem swivel_cont {u : E} (hu : u ≠ 0) (w x : E) :
    ContinuousAt (fun p : ℝ × E => swivel u w p.1 p.2) (0,x) := by
  have h0 : ‖u+(0:ℝ) • w‖^2 ≠ 0 := by
    simpa only [zero_smul,add_zero] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let R := (Submodule.span ℝ {u}).reflection
  change ContinuousAt (fun p : ℝ × E =>
    (Submodule.span ℝ {u+p.1 • w}).reflection (R p.2)) (0,x)
  simp only [reflect_line,coeff]
  have hr : Continuous R := R.continuous
  fun_prop (disch := assumption)

end

/-! ### 20. Avoiding two orthogonal incidences is stable -/

section
set_option maxHeartbeats 110000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Openness along perturbations. This formulation only requires joint
continuity of the perturbation at time zero. -/
noncomputable def Stable (P : (E ≃ₗᵢ[ℝ] E) → Prop) : Prop :=
  ∀ (R : E ≃ₗᵢ[ℝ] E), P R → ∀ S : ℝ → E ≃ₗᵢ[ℝ] E, S 0 = R →
    (∀ x : E, ContinuousAt (fun p : ℝ × E => S p.1 p.2) (0,x)) →
    ∀ᶠ t in 𝓝 (0:ℝ), P (S t)

theorem Stable.left {P : (E ≃ₗᵢ[ℝ] E) → Prop} (h : Stable P)
    {R : E ≃ₗᵢ[ℝ] E} (hR : P R) {u : E} (hu : u ≠ 0) (w : E) :
    ∀ᶠ t in 𝓝 (0:ℝ), P (R.trans (swivel u w t)) := by
  refine h R hR (fun t => R.trans (swivel u w t)) ?_ ?_
  · apply LinearIsometryEquiv.ext
    intro x
    rw [LinearIsometryEquiv.trans_apply,swivel_zero]
  · intro x
    let g := fun p : ℝ × E => (p.1,R p.2)
    have hg : Continuous g := continuous_fst.prodMk (R.continuous.comp continuous_snd)
    exact (swivel_cont hu w (R x)).comp_of_eq (f := g) hg.continuousAt rfl

theorem Stable.right {P : (E ≃ₗᵢ[ℝ] E) → Prop} (h : Stable P)
    {R : E ≃ₗᵢ[ℝ] E} (hR : P R) {u : E} (hu : u ≠ 0) (w : E) :
    ∀ᶠ t in 𝓝 (0:ℝ), P ((swivel u w t).trans R) := by
  refine h R hR (fun t => (swivel u w t).trans R) ?_ ?_
  · apply LinearIsometryEquiv.ext
    intro x
    rw [LinearIsometryEquiv.trans_apply,swivel_zero]
  · intro x
    exact R.continuous.continuousAt.comp (swivel_cont hu w x)

/-- A single forbidden subspace incidence. -/
structure Barrier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : Set E
  V : Set E
  W : Submodule ℝ E
  cu : IsClosed U
  cv : IsClosed V
  nu : ∀ x ∈ U, ‖x‖ = 1
  nv : ∀ y ∈ V, ‖y‖ = 1
  cross : ∀ x ∈ U, ∀ y ∈ V, 0 ≤ ⟪x,y⟫

namespace Barrier
variable [FiniteDimensional ℝ E]
variable (A : Barrier E)

noncomputable def Good (R : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ x ∈ A.W, R x ∈ A.U → ∀ y ∈ A.Wᗮ, R y ∈ A.V → False

theorem miss {W : Submodule ℝ E} {U : Set E} (cu : IsClosed U)
    (nu : ∀ x ∈ U, ‖x‖ = 1) :
    Stable (fun R : E ≃ₗᵢ[ℝ] E => ∀ x ∈ W, R x ∉ U) := by
  intro R hg S he hc
  let K := sphere (0:E) 1 ∩ (W : Set E)
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right W.closed_of_finiteDimensional
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, S t x ∉ U := by
    apply persist (P := fun t x => S t x ∉ U) hk
    intro x hx
    have hn : S 0 x ∈ Uᶜ := by rw [he]; exact hg x hx.2
    exact (hc x).tendsto (cu.isOpen_compl.mem_nhds hn)
  filter_upwards [hh] with t ht
  intro x hx hu
  have h1 : x ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,← (S t).norm_map x]
    exact nu _ hu
  exact ht x ⟨h1,hx⟩ hu

theorem stable : Stable A.Good := by
  intro R hg S he hc
  by_cases h : ∃ x ∈ A.W, R x ∈ A.U
  · obtain ⟨x,hx,hu⟩ := h
    have h' : ∀ y ∈ A.Wᗮ, R y ∉ A.V := hg x hx hu
    filter_upwards [miss (W := A.Wᗮ) A.cv A.nv R h' S he hc] with t ht
    exact fun _ _ _ => ht
  · push_neg at h
    filter_upwards [miss (W := A.W) A.cu A.nu R h S he hc] with t ht
    exact fun x hx hu => (ht x hx hu).elim
end Barrier

end

/-! ### 21. Strict decrease of the intersection dimension -/

section
set_option maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The part of the source subspace mapped into L. -/
noncomputable def meetSpace (W L : Submodule ℝ E) (R : E ≃ₗᵢ[ℝ] E) :=
  W ⊓ L.comap R.toLinearEquiv.toLinearMap

theorem meet_iff {W L : Submodule ℝ E} {R : E ≃ₗᵢ[ℝ] E} {x : E} :
    x ∈ meetSpace W L R ↔ x ∈ W ∧ R x ∈ L := Iff.rfl

theorem meet_left {W L : Submodule ℝ E} {R : E ≃ₗᵢ[ℝ] E}
    {u w : E} (hu : u ∈ L) (hw : w ∈ L) (t : ℝ) :
    meetSpace W L (R.trans (swivel u w t)) = meetSpace W L R := by
  apply Submodule.ext
  intro y
  rw [meet_iff,meet_iff,LinearIsometryEquiv.trans_apply]
  obtain ⟨b,c,h⟩ := swivel_form u w (R y) t
  rw [h,L.add_mem_iff_left (L.smul_mem c hw),L.add_mem_iff_left (L.smul_mem b hu)]

theorem meet_drop {W L : Submodule ℝ E} {R : E ≃ₗᵢ[ℝ] E}
    {x y : E} (hx : x ∈ W) (hu : R x ∈ L)
    (hy : y ∈ Wᗮ) (hv : R y ∈ Lᗮ) (hy1 : ‖y‖ = 1)
    {t : ℝ} (ht : 0 < t) (hk : 1 < coeff (x+t • y) x) :
    meetSpace W L ((swivel x y t).trans R) < meetSpace W L R := by
  have hx0 : ⟪x,y⟫ = 0 := (W.mem_orthogonal _).mp hy _ hx
  have hy0 : ⟪y,y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hy1,one_pow]
  have he : ∀ z, R z ∈ L → ⟪z,y⟫ = 0 := by
    intro z hz
    rw [← R.inner_map_map]
    exact (L.mem_orthogonal _).mp hv _ hz
  constructor
  · intro z hz
    obtain ⟨hz,hz'⟩ := meet_iff.mp hz
    rw [LinearIsometryEquiv.trans_apply] at hz'
    obtain ⟨b,c,h⟩ := swivel_form x y z t
    have h0 := he _ hz'
    rw [h,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      hx0,hy0,(W.mem_orthogonal _).mp hy _ hz] at h0
    have hcz : c = 0 := by linarith only [h0]
    rw [h,hcz,zero_smul,add_zero,map_add,map_smul,
      L.add_mem_iff_left (L.smul_mem b hu)] at hz'
    exact meet_iff.mpr ⟨hz,hz'⟩
  · intro hle
    have h := (meet_iff.mp (hle (meet_iff.mpr ⟨hx,hu⟩))).2
    rw [LinearIsometryEquiv.trans_apply] at h
    have hz := he _ h
    rw [swivel_moves,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      hx0,hy0,mul_zero,mul_one,zero_add] at hz
    exact (mul_pos (lt_trans zero_lt_one hk) ht).ne' hz

end

/-! ### 22. Simultaneous avoidance of finitely many incidences -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Minimize intersection dimension subject to all previous open constraints.
A perturbation inside L forces any remaining orthogonal witness into Lᗮ.
A second perturbation would then strictly lower the dimension. -/
theorem Barrier.insert_good (A : Barrier E) {P : (E ≃ₗᵢ[ℝ] E) → Prop}
    (openP : Stable P) (ex : ∃ R, P R) : ∃ R, P R ∧ A.Good R := by
  classical
  let L := Submodule.span ℝ A.U
  let f := fun R => Module.finrank ℝ (meetSpace A.W L R)
  have ne : ∃ n : ℕ, ∃ R, P R ∧ f R = n := by
    obtain ⟨R,hR⟩ := ex
    exact ⟨_,R,hR,rfl⟩
  obtain ⟨R,hR,hmin⟩ := Nat.find_spec ne
  by_cases h : A.Good R
  · exact ⟨R,hR,h⟩
  unfold Barrier.Good at h
  push_neg at h
  obtain ⟨x,hx,hU,_⟩ := h
  let u := R x
  have hu : u ∈ L := Submodule.subset_span hU
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖u‖ = 1 from A.nu _ hU]; exact one_ne_zero)
  have hx0 : x ≠ 0 := fun h => hn (by simp [u,h])
  obtain ⟨w,hw,hbasis⟩ := basis_sum A.U
  obtain ⟨t,ht,hR',hk⟩ := small_pos ((openP.left hR hn w).and (coeff_large hn w))
  let S := R.trans (swivel u w t)
  have he : meetSpace A.W L S = meetSpace A.W L R := meet_left (R := R) hu hw t
  have hux : S x ∈ L :=
    (meet_iff.mp (show x ∈ meetSpace A.W L S by rw [he]; exact meet_iff.mpr ⟨hx,hu⟩)).2
  refine ⟨S,hR',?_⟩
  intro _ _ _ y hy hv
  have h0 : ⟪swivel u w t u,S y⟫ = 0 := by
    change ⟪S x,S y⟫ = 0
    rw [S.inner_map_map]
    exact (A.W.mem_orthogonal _).mp hy _ hx
  have hpos : 0 ≤ ⟪u,S y⟫ := A.cross _ hU _ hv
  obtain ⟨hp,hw'⟩ := hbasis (S y) (fun z hz => A.cross _ hz _ hv)
  have horth : S y ∈ Lᗮ := by
    apply hw'
    rw [swivel_moves,inner_add_left,real_inner_smul_left,real_inner_smul_left] at h0
    have hnn := mul_nonneg (sub_nonneg.mpr hk.le) hpos
    have hp' := mul_pos (lt_trans zero_lt_one hk) ht
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; linarith only [h0,hnn]) hp') hp
  obtain ⟨e,he',hS,hk'⟩ := small_pos ((openP.right (R := S) hR' hx0 y).and (coeff_large hx0 y))
  have hy1 : ‖y‖ = 1 := by rw [← S.norm_map y]; exact A.nv _ hv
  have hdrop := meet_drop (R := S) hx hux hy horth hy1 he' hk'
  rw [he] at hdrop
  have hlt : f ((swivel x y e).trans S) < f R := Submodule.finrank_lt_finrank_of_lt hdrop
  rw [hmin] at hlt
  exact (not_le_of_gt hlt) (Nat.find_min' ne ⟨_,hS,rfl⟩)

/-- One rotation simultaneously avoids any finite family of incidences. -/
theorem avoid_all (A : Set (Barrier E)) (hA : A.Finite) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ a ∈ A, a.Good R := by
  classical
  induction A,hA using Set.Finite.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E,fun _ h => h.elim⟩
  | @insert a A _ hA ih =>
    have h : Stable (fun R => ∀ b ∈ A, b.Good R) := by
      intro R hR S hS hc
      exact (eventually_all_finite hA).mpr fun b hb => b.stable R (hR b hb) S hS hc
    obtain ⟨R,hR,hr⟩ := a.insert_good h ih
    exact ⟨R,fun b hb => by rcases hb with rfl|hb; exact hr; exact hR b hb⟩

end

/-! ### 23. Nonnegative spans and orthogonal supports -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegative linear combinations, written inductively so we never
have to choose or order the nonzero coefficients. -/
inductive PosSpan (G : Set E) : E → Prop
  | zero : PosSpan G 0
  | ray {x : E} (hx : x ∈ G) : PosSpan G x
  | add {x y : E} (hx : PosSpan G x) (hy : PosSpan G y) : PosSpan G (x+y)
  | scale {x : E} (hx : PosSpan G x) (t : ℝ) (ht : 0 ≤ t) : PosSpan G (t • x)

namespace PosSpan
variable {G J : Set E} {x y : E}

theorem extend (h : PosSpan G x) (hj : ∀ z ∈ G, PosSpan J z) : PosSpan J x := by
  induction h with
  | zero => exact .zero
  | ray hz => exact hj _ hz
  | add _ _ i j => exact .add i j
  | scale _ t ht i => exact .scale i t ht

theorem mono (h : PosSpan G x) (hj : G ⊆ J) : PosSpan J x :=
  h.extend fun _ hz => .ray (hj hz)

theorem nonnegative (h : PosSpan G x) {f : E →ₗ[ℝ] ℝ} (hf : ∀ z ∈ G, 0 ≤ f z) :
    0 ≤ f x := by
  induction h with
  | zero => rw [map_zero]
  | ray hz => exact hf _ hz
  | add _ _ i j => rw [map_add]; exact add_nonneg i j
  | scale _ t ht i => rw [map_smul,smul_eq_mul]; exact mul_nonneg ht i

theorem orthogonal_support (h : PosSpan G x) (hy : ∀ z ∈ G, 0 ≤ ⟪z,y⟫)
    (he : ⟪x,y⟫ = 0) : x ∈ Submodule.span ℝ {z ∈ G | ⟪z,y⟫ = 0} := by
  have aux : ∀ z, PosSpan G z → 0 ≤ ⟪z,y⟫ := by
    intro z hz
    induction hz with
    | zero => rw [inner_zero_left]
    | ray hz => exact hy _ hz
    | add _ _ i j => rw [inner_add_left]; exact add_nonneg i j
    | scale _ t ht i => rw [real_inner_smul_left]; exact mul_nonneg ht i
  induction h with
  | zero => exact Submodule.zero_mem _
  | ray hz => exact Submodule.subset_span ⟨hz,he⟩
  | add hx hz i j =>
    rw [inner_add_left] at he
    have h1 := aux _ hx
    have h2 := aux _ hz
    exact Submodule.add_mem _ (i (by linarith)) (j (by linarith))
  | scale h t ht i =>
    rcases ht.eq_or_lt with rfl|ht'
    · rw [zero_smul]; exact Submodule.zero_mem _
    · rw [real_inner_smul_left] at he
      exact Submodule.smul_mem _ t (i ((mul_eq_zero.mp he).resolve_left ht'.ne'))

theorem sum {ι : Type*} (I : Finset ι) (v : ι → E) (h : ∀ i ∈ I, PosSpan G (v i)) :
    PosSpan G (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem full [FiniteDimensional ℝ E] : ∃ G : Set E, G.Finite ∧ ∀ x, PosSpan G x := by
  let b := Module.finBasis ℝ E
  let G := range b ∪ range (fun i => -b i)
  refine ⟨G,(finite_range _).union (finite_range _),fun x => ?_⟩
  have h : PosSpan G (∑ i, (b.repr x) i • b i) := by
    apply sum
    intro i _
    rcases le_total 0 ((b.repr x) i) with h|h
    · have hi : PosSpan G (b i) := .ray (Or.inl ⟨i,rfl⟩)
      exact hi.scale _ h
    · have hi : PosSpan G (-b i) := .ray (Or.inr ⟨i,rfl⟩)
      simpa only [neg_smul,smul_neg,neg_neg] using hi.scale _ (neg_nonneg.mpr h)
  rwa [b.sum_repr] at h
end PosSpan

end

/-! ### 24. New rays created by cutting a cone -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A cut ray from the two sides of a homogeneous hyperplane. -/
noncomputable def edgeRay (f : E →ₗ[ℝ] ℝ) (p q : E) := f p • q - f q • p

namespace PosSpan
variable {G J : Set E} {x y : E}

theorem split (h : PosSpan G x) (f : E →ₗ[ℝ] ℝ) :
    ∃ p q, x = p+q ∧ PosSpan {z ∈ G | 0 ≤ f z} p ∧ PosSpan {z ∈ G | f z < 0} q := by
  induction h with
  | zero => exact ⟨0,0,(zero_add _).symm,.zero,.zero⟩
  | @ray x hx =>
    rcases le_or_gt 0 (f x) with he|he
    · exact ⟨x,0,(add_zero _).symm,.ray ⟨hx,he⟩,.zero⟩
    · exact ⟨0,x,(zero_add _).symm,.zero,.ray ⟨hx,he⟩⟩
  | add _ _ i j =>
    obtain ⟨p,q,rfl,hp,hq⟩ := i
    obtain ⟨p',q',rfl,hp',hq'⟩ := j
    exact ⟨p+p',q+q',by abel,.add hp hp',.add hq hq'⟩
  | scale _ t ht i =>
    obtain ⟨p,q,rfl,hp,hq⟩ := i
    exact ⟨t • p,t • q,smul_add _ _ _,.scale hp _ ht,.scale hq _ ht⟩

theorem neg_part (h : PosSpan G x) {f : E →ₗ[ℝ] ℝ} (hn : ∀ z ∈ G, f z < 0) :
    x = 0 ∨ f x < 0 := by
  induction h with
  | zero => exact Or.inl rfl
  | ray h => exact Or.inr (hn _ h)
  | add _ _ i j =>
    rcases i with rfl|hi
    · rw [zero_add]; exact j
    rcases j with rfl|hj
    · rw [add_zero]; exact Or.inr hi
    rw [map_add]
    exact Or.inr (add_neg hi hj)
  | scale _ t ht i =>
    rcases i with rfl|hi
    · exact Or.inl (smul_zero _)
    rcases ht.eq_or_lt with rfl|ht
    · exact Or.inl (zero_smul _ _)
    rw [map_smul,smul_eq_mul]
    exact Or.inr (mul_neg_of_pos_of_neg ht hi)

theorem edge (hp : PosSpan G x) (hq : PosSpan J y) (f : E →ₗ[ℝ] ℝ) :
    PosSpan (image2 (edgeRay f) G J) (edgeRay f x y) := by
  induction hp with
  | zero => simp only [edgeRay,map_zero,zero_smul,smul_zero,sub_zero]; exact .zero
  | @ray x hx =>
    induction hq with
    | zero => simp only [edgeRay,map_zero,zero_smul,smul_zero,sub_zero]; exact .zero
    | ray hy => exact .ray (mem_image2_of_mem hx hy)
    | @add y z _ _ i j =>
      have e : edgeRay f x (y+z) = edgeRay f x y + edgeRay f x z := by
        simp only [edgeRay,map_add,smul_add,add_smul]
        abel
      rw [e]
      exact .add i j
    | @scale y _ t ht i =>
      have e : edgeRay f x (t • y) = t • edgeRay f x y := by
        simp only [edgeRay,map_smul,smul_eq_mul,smul_sub,mul_smul]
        rw [smul_comm (f x) t]
      rw [e]
      exact i.scale _ ht
  | @add x z _ _ i j =>
    have e : edgeRay f (x+z) y = edgeRay f x y + edgeRay f z y := by
      simp only [edgeRay,map_add,smul_add,add_smul]
      abel
    rw [e]
    exact .add i j
  | @scale x _ t ht i =>
    have e : edgeRay f (t • x) y = t • edgeRay f x y := by
      simp only [edgeRay,map_smul,smul_eq_mul,smul_sub,mul_smul]
      rw [smul_comm (f y) t]
    rw [e]
    exact i.scale _ ht
end PosSpan

end

/-! ### 25. Finite generation after a linear cut -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite generation survives a closed homogeneous halfspace cut. -/
theorem cut_generators (G : Set E) (hg : G.Finite) (f : E →ₗ[ℝ] ℝ) :
    ∃ J : Set E, J.Finite ∧ {x | PosSpan G x ∧ 0 ≤ f x} = {x | PosSpan J x} := by
  let P := {z ∈ G | 0 ≤ f z}
  let N := {z ∈ G | f z < 0}
  let J := P ∪ image2 (edgeRay f) P N
  have hp : P.Finite := hg.subset (fun _ h => h.1)
  have hn : N.Finite := hg.subset (fun _ h => h.1)
  refine ⟨J,hp.union (hp.image2 _ hn),Set.ext fun x => ?_⟩
  change PosSpan G x ∧ 0 ≤ f x ↔ PosSpan J x
  constructor
  · rintro ⟨hx,hfx⟩
    obtain ⟨p,q,rfl,hp',hq'⟩ := hx.split f
    have hj : PosSpan J p := hp'.mono subset_union_left
    rcases hq'.neg_part (f := f) (fun _ h => h.2) with h|h
    · rwa [h,add_zero]
    have hpos : 0 < f p := by rw [map_add] at hfx; linarith
    have he : PosSpan J (edgeRay f p q) := (hp'.edge hq' f).mono subset_union_right
    have hsum := (hj.scale _ hfx).add he
    have heq : f (p+q) • p + edgeRay f p q = f p • (p+q) := by
      rw [map_add,add_smul,smul_add,edgeRay]
      abel
    rw [heq] at hsum
    simpa only [inv_smul_smul₀ hpos.ne'] using hsum.scale (f p)⁻¹ (inv_pos.mpr hpos).le
  · have hgen : ∀ x ∈ J, PosSpan G x ∧ 0 ≤ f x := by
      intro u hu
      rcases hu with hu|hu
      · exact ⟨.ray hu.1,hu.2⟩
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_image2.mp hu
      constructor
      · have hq' : PosSpan G q := .ray hq.1
        have hp' : PosSpan G p := .ray hp.1
        rw [edgeRay,sub_eq_add_neg,← neg_smul]
        exact .add (hq'.scale _ hp.2) (hp'.scale _ (neg_nonneg.mpr hq.2.le))
      · rw [edgeRay,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        exact le_of_eq (by ring)
    intro hx
    exact ⟨hx.extend (fun z hz => (hgen z hz).1),
      hx.nonnegative (fun z hz => (hgen z hz).2)⟩

/-- A finite union of cones with finite ray lists. The union need not be convex. -/
inductive Pieces : Set E → Prop
  | empty : Pieces ∅
  | cone (G : Set E) (h : G.Finite) : Pieces {x | PosSpan G x}
  | union {A B : Set E} (ha : Pieces A) (hb : Pieces B) : Pieces (A ∪ B)

namespace Pieces
variable {A : Set E}

theorem whole [FiniteDimensional ℝ E] : Pieces (univ : Set E) := by
  obtain ⟨G,hg,hx⟩ := PosSpan.full (E := E)
  have e : univ = {x | PosSpan G x} := Set.ext fun x => iff_of_true (mem_univ _) (hx x)
  rw [e]
  exact .cone _ hg

theorem half (h : Pieces A) (f : E →ₗ[ℝ] ℝ) : Pieces {x ∈ A | 0 ≤ f x} := by
  induction h with
  | empty => simp only [mem_empty_iff_false,false_and,setOf_false]; exact .empty
  | cone G hg =>
    obtain ⟨J,hj,e⟩ := cut_generators G hg f
    rw [show {x ∈ {x | PosSpan G x} | 0 ≤ f x} = _ from e]
    exact .cone _ hj
  | @union A B _ _ i j =>
    change Pieces ((A ∪ B) ∩ {x | 0 ≤ f x})
    rw [union_inter_distrib_right]
    exact i.union j

theorem generated (h : Pieces A) :
    ∃ G : Set E, G.Finite ∧ G ⊆ A ∧ ∀ x ∈ A, PosSpan G x := by
  induction h with
  | empty => exact ⟨∅,finite_empty,Subset.rfl,fun _ he => he.elim⟩
  | cone G hg => exact ⟨G,hg,fun _ hx => PosSpan.ray hx,fun _ hx => hx⟩
  | union _ _ i j =>
    obtain ⟨G,hg,hg',gi⟩ := i
    obtain ⟨J,hj,hj',ji⟩ := j
    refine ⟨G ∪ J,hg.union hj,union_subset_union hg' hj',?_⟩
    intro x hx
    rcases hx with hx|hx
    · exact (gi _ hx).mono subset_union_left
    · exact (ji _ hx).mono subset_union_right

theorem scale (h : Pieces A) {x : E} (hx : x ∈ A) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ A := by
  induction h with
  | empty => exact hx.elim
  | cone G hg => exact PosSpan.scale hx t ht
  | union _ _ i j => exact hx.imp i j

end Pieces

end

/-! ### 26. Chambers defined by weak linear inequalities -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed predicates built from homogeneous linear inequalities by finite
conjunctions and disjunctions. The cut invariant supplies the actual ray lists. -/
structure Poly (P : E → Prop) : Prop where
  closed : IsClosed {x | P x}
  cut : ∀ A, Pieces A → Pieces {x ∈ A | P x}

namespace Poly
variable {P Q : E → Prop}

theorem iff (h : Poly P) (e : ∀ x, P x ↔ Q x) : Poly Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

theorem pure (p : Prop) : Poly (fun _ : E => p) := by
  by_cases hp : p
  · constructor
    · simp [hp]
    · intro A ha
      simpa [hp] using ha
  · constructor
    · simp [hp]
    · intro A _
      simp only [hp,and_false,setOf_false]
      exact .empty

theorem and (hp : Poly P) (hq : Poly Q) : Poly (fun x => P x ∧ Q x) := by
  refine ⟨hp.closed.inter hq.closed,fun A ha => ?_⟩
  simpa only [mem_setOf_eq,and_assoc] using hq.cut _ (hp.cut A ha)

theorem or (hp : Poly P) (hq : Poly Q) : Poly (fun x => P x ∨ Q x) := by
  refine ⟨hp.closed.union hq.closed,fun A ha => ?_⟩
  change Pieces (A ∩ ({x | P x} ∪ {x | Q x}))
  rw [inter_union_distrib_left]
  exact (hp.cut A ha).union (hq.cut A ha)

theorem all {ι : Type*} [Finite ι] {F : ι → E → Prop}
    (h : ∀ i, Poly (F i)) : Poly (fun x => ∀ i, F i x) := by
  classical
  have aux : ∀ I : Set ι, I.Finite → Poly (fun x => ∀ i ∈ I, F i x) := by
    intro I hi
    induction I,hi using Set.Finite.induction_on with
    | empty => simpa using (pure (E := E) True)
    | @insert i I _ _ ih =>
      simpa only [Set.forall_mem_insert] using (h i).and ih
  simpa using aux univ finite_univ

theorem some {ι : Type*} [Finite ι] {F : ι → E → Prop}
    (h : ∀ i, Poly (F i)) : Poly (fun x => ∃ i, F i x) := by
  classical
  have aux : ∀ I : Set ι, I.Finite → Poly (fun x => ∃ i ∈ I, F i x) := by
    intro I hi
    induction I,hi using Set.Finite.induction_on with
    | empty => simpa using (pure (E := E) False)
    | @insert i I _ _ ih =>
      simpa only [Set.exists_mem_insert] using (h i).or ih
  simpa using aux univ finite_univ

variable [FiniteDimensional ℝ E]

theorem pieces (h : Poly P) : Pieces {x | P x} := by
  simpa using h.cut univ .whole

theorem nonneg (f : E →ₗ[ℝ] ℝ) : Poly (fun x => 0 ≤ f x) :=
  ⟨isClosed_le continuous_const f.continuous_of_finiteDimensional,fun _ h => h.half f⟩

theorem le (f g : E →ₗ[ℝ] ℝ) : Poly (fun x => f x ≤ g x) :=
  (nonneg (g-f)).iff fun x => by rw [LinearMap.sub_apply,sub_nonneg]

end Poly

end

/-! ### 27. Finite support subspaces and directional closures -/

section
set_option maxHeartbeats 200000

/-- For a shared orthogonal pair the support of the first vector spans
a subspace perpendicular to the second. Only finitely many spans occur. -/
theorem Pieces.support {m : ℕ} {C : Set (V m)} (h : Pieces C)
    (hn : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪x,y⟫) :
    ∃ A : Set (Submodule ℝ (V m)), A.Finite ∧ ∀ x ∈ C, ∀ y ∈ C,
      ⟪x,y⟫ = 0 → ∃ W ∈ A, x ∈ W ∧ y ∈ Wᗮ := by
  obtain ⟨G,hg,gs,hx⟩ := h.generated
  refine ⟨(Submodule.span ℝ) '' (𝒫 G),hg.powerset.image _,?_⟩
  intro x hx' y hy he
  let J := {z ∈ G | ⟪z,y⟫ = 0}
  refine ⟨Submodule.span ℝ J,⟨J,(fun _ hz => hz.1),rfl⟩,
    (hx _ hx').orthogonal_support (fun z hz => hn z (gs hz) y hy) he,?_⟩
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => exact hu.2
  | zero => exact inner_zero_left _
  | add x z _ _ hx hz => rw [inner_add_left,hx,hz,add_zero]
  | smul a x _ hx => rw [real_inner_smul_left,hx,mul_zero]

section Directions
variable {m : ℕ}

/-- A closed set of unit directions containing all required normalized
vectors, even if the starting set contains zero or is not closed. -/
noncomputable def polarDirs (Y : Set (V m)) :=
  {u : V m | ‖u‖ = 1 ∧ ∀ y ∈ Y, 0 ≤ ⟪u,y⟫}

theorem polar_closed (Y : Set (V m)) : IsClosed (polarDirs Y) := by
  have hc : IsClosed {u : V m | ∀ y ∈ Y, 0 ≤ ⟪u,y⟫} := by
    simp_rw [setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  exact (isClosed_eq continuous_norm continuous_const).inter hc

noncomputable def direction (x : V m) := ‖x‖⁻¹ • x

theorem in_polar {Y : Set (V m)} {x : V m} (hx : x ≠ 0) (h : ∀ y ∈ Y, 0 ≤ ⟪x,y⟫) :
    direction x ∈ polarDirs Y := by
  have hn := norm_pos_iff.mpr hx
  unfold direction
  constructor
  · rw [norm_smul_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  · intro y hy
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_pos.mpr hn).le (h _ hy)

theorem Fan.direction_mem {ι : Type*} (C : Fan m ι) {i : ι} {x : V m}
    (hx : x ∈ C.cell i) : direction x ∈ C.cell i :=
  C.scale i _ hx _ (inv_nonneg.mpr (norm_nonneg _))

theorem Fan.spans {ι : Type*} [Finite ι] (C : Fan m ι)
    (hp : ∀ i, Pieces (C.cell i)) :
    ∃ A : Set (Submodule ℝ (V m)), A.Finite ∧
      ∀ i, ∀ x ∈ C.cell i, ∀ y ∈ C.cell i, ⟪x,y⟫ = 0 → ∃ W ∈ A, x ∈ W ∧ y ∈ Wᗮ := by
  choose S hs hw using fun i => (hp i).support (C.acute i)
  refine ⟨⋃ i, S i,finite_iUnion hs,?_⟩
  intro i x hx y hy he
  obtain ⟨W,hW,hx',hy'⟩ := hw i x hx y hy he
  exact ⟨W,mem_iUnion.mpr ⟨i,hW⟩,hx',hy'⟩

end Directions

end

/-! ### 28. Rotating all horizontal labels at once -/

section
set_option maxHeartbeats 200000

section Rotate
variable {m : ℕ} {ι : Type*} [Finite ι]

/-- Simultaneous rotation of the entire finite family. The cross sets X,Y
need not be closed. Zeros are excluded only at the point of normalization. -/
theorem Fan.separate (C : Fan m ι) (hp : ∀ i, Pieces (C.cell i))
    (X Y : Set (V m)) (h : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ ⟪x,y⟫) :
    ∃ R : V m ≃ₗᵢ[ℝ] V m, ∀ i, ∀ x ∈ X, ∀ y ∈ Y,
      x ∈ (C.rotate R).cell i → y ∈ (C.rotate R).cell i →
      x ≠ 0 → y ≠ 0 → 0 < ⟪x,y⟫ := by
  let U := polarDirs Y
  let F := fun W : Submodule ℝ (V m) =>
    ({ U := U, V := polarDirs U, W := W, cu := polar_closed Y, cv := polar_closed U
       nu := fun _ hx => hx.1, nv := fun _ hy => hy.1
       cross := fun x hx y hy => by rw [real_inner_comm]; exact hy.2 x hx } : Barrier (V m))
  obtain ⟨A,ha,hs⟩ := C.spans hp
  obtain ⟨R,hR⟩ := avoid_all (F '' A) (ha.image _)
  refine ⟨R,?_⟩
  intro i x hx y hy cx cy nx ny
  apply (h x hx y hy).lt_of_ne
  intro he
  have du : direction x ∈ U := in_polar nx (h x hx)
  have dv : direction y ∈ polarDirs U := in_polar ny fun z hz => by
    rw [real_inner_comm]
    exact hz.2 _ hy
  have he' : ⟪R.symm (direction x), R.symm (direction y)⟫ = 0 := by
    rw [R.symm.inner_map_map,direction,direction,real_inner_smul_left,
      real_inner_smul_right,← he,mul_zero,mul_zero]
  obtain ⟨W,hw,hx',hy'⟩ := hs i (R.symm (direction x)) ((C.rotate R).direction_mem cx)
    (R.symm (direction y)) ((C.rotate R).direction_mem cy) he'
  have good : (F W).Good R := hR _ ⟨W,hw,rfl⟩
  exact good _ hx' (by rw [R.apply_symm_apply]; exact du) _ hy'
    (by rw [R.apply_symm_apply]; exact dv)

variable {K : Set (V (m+2))} {D a r s : ℝ}

/-- Each shared nonzero low/high pair has strictly positive horizontal product. -/
noncomputable def Separated (K : Set (V (m+2))) (a r : ℝ) (C : Fan m ι) : Prop :=
  ∀ i, ∀ x ∈ K, ∀ y ∈ K, Low a r x → High r y → H x ∈ C.cell i → H y ∈ C.cell i →
    H x ≠ 0 → H y ≠ 0 → 0 < ⟪H x,H y⟫

theorem Tight.separate (F : Tight K D a r s) (C : Fan m ι) (hp : ∀ i, Pieces (C.cell i)) :
    ∃ R : V m ≃ₗᵢ[ℝ] V m, Separated K a r (C.rotate R) := by
  let X := H '' {x ∈ K | Low a r x}
  let Y := H '' {y ∈ K | High r y}
  have h : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ ⟪x,y⟫ := by
    rintro _ ⟨x,⟨hx,hl⟩,rfl⟩ _ ⟨y,⟨hy,hh⟩,rfl⟩
    exact F.low_high hx hy hl hh
  obtain ⟨R,hR⟩ := C.separate hp X Y h
  exact ⟨R,fun i x hx y hy hl hh => hR i _ ⟨x,⟨hx,hl⟩,rfl⟩ _ ⟨y,⟨hy,hh⟩,rfl⟩⟩
end Rotate

end

/-! ## V. The two-cap case in Section 4 -/

/-! ### 29. The exceptional low point -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

variable {ι : Type*} {C : Fan m ι} {i : ι}
namespace Tight
variable (F : Tight K D a r s)
include F

theorem nonpos {x y : V (m+2)} (cx : H x ∈ C.cell i)
    (cy : H y ∈ C.cell i) (h : D ≤ dist x y) : sep a x y ≤ 0 := by
  have hh := (sq_le_sq₀ F.pos.le dist_nonneg).mpr h
  linarith only [F.lower x y,hh,C.acute i _ cx _ cy]

theorem below {x y} (hx : x ∈ K) (hy : y ∈ K)
    (zx : Z x < r) (zy : Z y < r) (cx : H x ∈ C.cell i) (cy : H y ∈ C.cell i) :
    dist x y < D :=
  F.strict (add_pos_of_pos_of_nonneg
    (tight_below F.apos F.rpos F.spos F.eqn (F.from_contact hx) (F.from_contact hy)
      (abs_nonneg _) (abs_nonneg _) (F.side_le hx) (F.side_le hy)
      (F.nonneg hx) (F.nonneg hy) zx zy) (C.acute i _ cx _ cy))

/-- A same-label diameter pair at the cut height must use a zero projection
on the low side. There is no restriction on the other height here. -/
theorem at_cut (hsep : Separated K a r C) {x y} (hx : x ∈ K) (hy : y ∈ K)
    (cx : H x ∈ C.cell i) (cy : H y ∈ C.cell i) (zy : Z y = r)
    (ty : |B y| < s) (h : D ≤ dist x y) :
    Low a r x ∧ High r y ∧ H x = 0 := by
  have hn := F.nonpos cx cy h
  obtain ⟨ht,hd,he⟩ := tight_end (F.from_contact hx) (abs_nonneg _) ty (F.nonneg hy) zy hn
  have hl : Low a r x := ⟨abs_eq_zero.mp ht,hd⟩
  have hh : High r y := ⟨zy,he⟩
  refine ⟨hl,hh,?_⟩
  by_contra hne
  have hp := hsep i x hx y hy hl hh cx cy hne (F.high_ne hh ty)
  exact (not_le_of_gt (F.strict (by rwa [low_high_sep hl hh,zero_add]))) h

theorem bottom {x p} (hx : x ∈ K) (hp : p ∈ K) (hl : Low a r p) (h0 : H p = 0) :
    Z p ≤ Z x ∧ (Z p = Z x → H x = 0) := by
  have he : (Z p-r)^2 = 3*s^2 := by
    have hw := slack_split p
    rw [hl.1,hl.2,h0,norm_zero,abs_zero] at hw
    linarith only [hw,F.eqn,F.unit]
  have h1 : (Z x-r)^2 + ‖H x‖^2 ≤ (Z p-r)^2 := by
    linarith only [he,F.cylinder hx,mul_nonneg F.spos.le (abs_nonneg (B x)),sq_nonneg |B x|]
  constructor
  · by_contra! ht
    have hc : Z x + Z p - 2*r < 0 := by linarith only [F.low_neg hp hl,F.rpos,ht]
    linarith only [h1,sq_nonneg ‖H x‖,mul_pos_of_neg_of_neg (sub_neg.mpr ht) hc]
  · intro hz
    rw [hz] at h1
    exact norm_eq_zero.mp (by nlinarith only [h1])

/-- The additional inequality supplied by the exceptional axial point. -/
theorem extra {p y} (hp : p ∈ K) (hl : Low a r p) (h0 : H p = 0) (hy : y ∈ K) :
    0 ≤ slack y + Z p*(Z y-r) := by
  have h := F.dot_bound hp hy
  rw [inner_split,hl.1,hl.2,h0,inner_zero_left] at h
  linarith only [h]

end Tight

end

/-! ### 30. The gap above the horizontal cut -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

variable {ι : Type*} {C : Fan m ι} {i : ι}
namespace Tight
variable (F : Tight K D a r s)
include F

theorem above (hsep : Separated K a r C)
    {p} (hp : p ∈ K) (hl : Low a r p) (h0 : H p = 0)
    {x y} (hx : x ∈ K) (hy : y ∈ K)
    (cx : H x ∈ C.cell i) (cy : H y ∈ C.cell i) (zy : r ≤ Z y)
    (ty : |B y| < s) (h : D ≤ dist x y) :
    H x = 0 ∧ slack y + Z p*(Z y-r) = 0 := by
  rcases zy.eq_or_lt with hz|hz
  · obtain ⟨_,hh,hx'⟩ := F.at_cut hsep hx hy cx cy hz.symm ty h
    exact ⟨hx',by rw [hh.1,hh.2,sub_self,mul_zero,add_zero]⟩
  have hn := F.nonpos cx cy h
  have hm := (gap_master (F.from_contact hx)).trans hn
  obtain ⟨h1,h2⟩ := F.bottom hx hp hl h0
  have hh := F.extra hp hl h0 hy
  have hp' := mul_nonneg (sub_nonneg.mpr ty.le) (abs_nonneg (B x))
  have he : Z p = Z x := by
    by_contra he
    have hr := mul_pos (sub_pos.mpr (lt_of_le_of_ne h1 he)) (sub_pos.mpr hz)
    linarith only [hm,hp',hh,hr]
  exact ⟨h2 he, le_antisymm (by rw [he]; linarith only [hm,hp']) hh⟩

end Tight

/-- It suffices to check ordered pairs with second height at or above r.
Pairs lying strictly below r have a positive scalar gap. -/
theorem Tight.safe_if (F : Tight K D a r s) {A : Set (V (m+2))}
    (sub : A ⊆ K) (hc : ∀ x ∈ A, H x ∈ C.cell i)
    (test : ∀ x ∈ A, ∀ y ∈ A, r ≤ Z y → D ≤ dist x y → False) :
    Safe D A := by
  intro x hx y hy
  rcases lt_or_ge (Z y) r with h|h
  · rcases lt_or_ge (Z x) r with h'|h'
    · exact F.below (sub hx) (sub hy) h' h (hc _ hx) (hc _ hy)
    · rw [dist_comm]
      exact lt_of_not_ge (test _ hy _ hx h')
  · exact lt_of_not_ge (test _ hx _ hy h)

end

/-! ### 31. Two tilted caps and their closed remainder -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

noncomputable def wall (r t : ℝ) := r*(1+2*t^2)

noncomputable def tilt (k : V m) (t : ℝ) (x : V (m+2)) :=
  Z x + t*(|B x|+⟪k,H x⟫)

noncomputable def remain (K : Set (V (m+2))) (r : ℝ) (k : V m) (t : ℝ) :=
  {x ∈ K | tilt k t x ≤ wall r t}

@[fun_prop] theorem tilt_cont (k : V m) (t : ℝ) : Continuous (tilt k t) := by
  unfold tilt
  fun_prop

theorem tilt_limit {k : V m} {t : ℝ} (ht : 0 < t) {x : V (m+2)} (hz : r ≤ Z x)
    (h : tilt k t x ≤ wall r t) : |B x| + ⟪k,H x⟫ ≤ 2*r*t := by
  unfold tilt wall at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [hz,h]

theorem small_tilt (s0 : 0 < s) (r : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 2*r*t < s := by
  have h : Continuous (fun t : ℝ => 2*r*t) := by fun_prop
  exact h.continuousAt.eventually_lt continuousAt_const (by simpa using s0)

namespace Tight
variable (F : Tight K D a r s)
include F

theorem compact_remain (k : V m) (t : ℝ) : IsCompact (remain K r k t) :=
  F.compact.inter_right (isClosed_le (tilt_cont k t) continuous_const)

theorem inside {k : V m} {t : ℝ} (ht : 0 < t) (ts : 2*r*t < s)
    {x} (hx : x ∈ remain K r k t) : |B x| < s := by
  by_contra! he
  obtain ⟨hz,h0⟩ := F.side_eq hx.1 he
  have hh := tilt_limit ht hz.ge hx.2
  rw [h0,inner_zero_right,add_zero] at hh
  exact (not_le_of_gt ts) (he.trans hh)

/-- The two caps cost two labels regardless of the horizontal cover. -/
theorem tilt_caps {k : V m} (hk : ‖k‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    Covered 2 D {x ∈ K | wall r t ≤ tilt k t x} := by
  have hc : ∀ b : ℝ, b^2 = t^2 →
      Covered 1 D {x ∈ K | wall r t ≤ Z x + b*B x + t*⟪k,H x⟫} := by
    intro b hb
    let w := join3 1 b (t • k)
    have hh : ‖w‖ ^ 2 ≤ 1+2*t^2 := by
      unfold w
      rw [join_norm,hb,norm_smul_of_nonneg ht.le,mul_pow]
      have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg k) zero_le_one).mpr hk)
        (sq_nonneg t)
      linarith only [h]
    have h2 : ‖w‖ < 1+2*t^2 := by
      apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      linarith only [hh,sq_pos_of_pos ht,sq_nonneg (t^2)]
    have h3 : r*‖w‖ < wall r t := mul_lt_mul_of_pos_left h2 F.rpos
    simpa only [w,join_inner,one_mul,real_inner_smul_left] using
      F.cap F.rpos.le F.radius w h3
  apply ((hc _ rfl).union (hc _ (neg_sq t))).mono le_rfl
  intro x hx
  have h := hx.2
  unfold tilt at h
  rcases le_total 0 (B x) with h'|h'
  · rw [abs_of_nonneg h'] at h
    exact Or.inl ⟨hx.1,by linarith only [h]⟩
  · rw [abs_of_nonpos h'] at h
    exact Or.inr ⟨hx.1,by linarith only [h]⟩

end Tight

end

/-! ### 32. When the exceptional point is absent -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

variable {ι : Type*} {C : Fan m ι}
noncomputable def Axial (K : Set (V (m+2))) (a r : ℝ) :=
  ∃ p ∈ K, Low a r p ∧ H p = 0

namespace Tight
variable (F : Tight K D a r s)
include F

/-- If the exceptional point is absent, an above-cut bad pair would
limit to one with second height r and second side coordinate zero.
The first point is allowed even to limit to either primary contact. -/
theorem absent_one (hsep : Separated K a r C) (ha : ¬ Axial K a r) (i : ι) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
      Safe D {x ∈ remain K r 0 t | H x ∈ C.cell i} := by
  let A := K ∩ H ⁻¹' C.cell i
  let Q := {p ∈ A ×ˢ A | r ≤ Z p.2 ∧ D ≤ dist p.1 p.2}
  have hc : IsCompact A := F.compact.inter_right ((C.closed i).preimage continuous_H)
  have hq : IsCompact Q := (hc.prod hc).inter_right
    ((isClosed_le continuous_const (continuous_Z.comp continuous_snd)).inter
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))
  let bad := fun t (p : V (m+2) × V (m+2)) => Z p.2 ≤ wall r t ∧ |B p.2| ≤ 2*r*t
  have hcl : IsClosed {p : ℝ × V (m+2) × V (m+2) | bad p.1 p.2} := by
    have hw : Continuous (wall r) := by unfold wall; fun_prop
    exact (isClosed_le (continuous_Z.comp continuous_snd.snd) (hw.comp continuous_fst)).inter
      (isClosed_le (continuous_B.comp continuous_snd.snd).abs
        (continuous_const.mul continuous_fst))
  have h0 : ∀ p ∈ Q, ¬ bad 0 p := by
    intro p hp h
    have hw : wall r 0 = r := by simp [wall]
    have hz := le_antisymm (h.1.trans_eq hw) hp.2.1
    have ht : |B p.2| < s := lt_of_le_of_lt (by simpa using h.2) F.spos
    obtain ⟨hl,_,he⟩ := F.at_cut hsep hp.1.1.1 hp.1.2.1
      (i := i) hp.1.1.2 hp.1.2.2 hz ht hp.2.2
    exact ha ⟨p.1,hp.1.1.1,hl,he⟩
  filter_upwards [persist_closed (P := bad) hq hcl h0] with t ht
  intro t0
  refine F.safe_if (C := C) (i := i) (fun _ hx => hx.1.1) (fun _ hx => hx.2) ?_
  intro x hx y hy hz h
  apply ht (x,y) ⟨⟨⟨hx.1.1,hx.2⟩,hy.1.1,hy.2⟩,hz,h⟩
  have h1 := hy.1.2
  change tilt (0 : V m) t y ≤ wall r t at h1
  have h2 := tilt_limit t0 hz h1
  simp only [tilt,inner_zero_left,add_zero] at h1 h2
  exact ⟨(le_add_of_nonneg_right (mul_nonneg t0.le (abs_nonneg _))).trans h1,h2⟩

theorem absent [Fintype ι] (hsep : Separated K a r C) (ha : ¬ Axial K a r) :
    Covered (Fintype.card ι + 2) D K := by
  obtain ⟨t,ht,hsafe⟩ := small_pos (eventually_all.mpr (F.absent_one hsep ha))
  refine Covered.attach (tilt 0 t) (Subset.refl K)
    (F.tilt_caps (k := 0) (by simp) ht) ?_
  apply C.restrict (F.compact_remain 0 t) H continuous_H
  exact fun i x hx cx y hy cy => hsafe i ht x ⟨hx,cx⟩ y ⟨hy,cy⟩
end Tight

end

/-! ### 33. Thickening the first label -/

section
set_option maxHeartbeats 200000

namespace Fan
variable {m : ℕ} {ι : Type*} (C : Fan m ι)

theorem first_axis : ∃ i, (0 : V m) ∈ C.cell i ∧ ∃ k : V m, ‖k‖ ≤ 1 ∧
    ∀ y ∈ C.cell i, y ≠ 0 → 0 < ⟪k,y⟫ := by
  obtain ⟨i,hi⟩ := C.covers 0
  refine ⟨i,hi,?_⟩
  by_cases h : ∃ x ∈ C.cell i, x ≠ 0
  · obtain ⟨k,hk,hh⟩ := positive_axis h (C.acute i)
    exact ⟨k,hk.le,hh⟩
  · exact ⟨0,by simp,fun y hy hn => (h ⟨y,hy,hn⟩).elim⟩

/-- Enlarge one compact class around the entire zero fiber and keep all
other classes a positive distance from zero. No new labels are introduced. -/
theorem thicken [Fintype ι] {E : Type*} [MetricSpace E] {A : Set E} {D : ℝ}
    (ha : IsCompact A) (f : E → V m) (hf : Continuous f)
    (i : ι) (hi : (0 : V m) ∈ C.cell i) (hs : Safe D {x ∈ A | f x ∈ C.cell i})
    (h : ∀ j, Safe D {x ∈ A | f x ∈ C.cell j ∧ f x ≠ 0}) :
    Covered (Fintype.card ι) D A := by
  classical
  let P := fun t x => f x ∈ C.cell i ∨ ‖f x‖ ≤ t
  have hp : IsClosed {p : ℝ × E | P p.1 p.2} :=
    ((C.closed i).preimage (hf.comp continuous_snd)).union
      (isClosed_le (hf.comp continuous_snd).norm continuous_fst)
  have hz : ∀ x, P 0 x → f x ∈ C.cell i := by
    intro x hx
    rcases hx with h'|h'
    · exact h'
    · rwa [norm_eq_zero.mp (le_antisymm h' (norm_nonneg _))]
  have h0 : Safe D {x ∈ A | P 0 x} :=
    fun x hx y hy => hs x ⟨hx.1,hz x hx.2⟩ y ⟨hy.1,hz y hy.2⟩
  obtain ⟨δ,hδ,hfirst⟩ := small_pos (persist_safe (P := P) ha hp h0)
  let T := fun j => if j = i then {x ∈ A | P δ x}
    else {x ∈ A | f x ∈ C.cell j ∧ δ ≤ ‖f x‖}
  refine Covered.build le_rfl T ?_ ?_
  · intro j
    unfold T
    split
    · exact ⟨ha.inter_right (((C.closed i).preimage hf).union
        (isClosed_le hf.norm continuous_const)),hfirst⟩
    · refine ⟨ha.inter_right (((C.closed j).preimage hf).inter
        (isClosed_le continuous_const hf.norm)),?_⟩
      intro x hx y hy
      exact h j x ⟨hx.1,hx.2.1,norm_pos_iff.mp (hδ.trans_le hx.2.2)⟩
        y ⟨hy.1,hy.2.1,norm_pos_iff.mp (hδ.trans_le hy.2.2)⟩
  · intro x hx
    rcases le_total ‖f x‖ δ with he|he
    · refine ⟨i,?_⟩
      rw [show T i = _ from if_pos (rfl : i = i)]
      exact ⟨hx,Or.inr he⟩
    obtain ⟨j,hj⟩ := C.covers (f x)
    refine ⟨j,?_⟩
    unfold T
    split
    · rename_i hji
      exact ⟨hx,Or.inl (hji ▸ hj)⟩
    · exact ⟨hx,hj,he⟩

end Fan

end

/-! ### 34. When the exceptional point is present -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

namespace Tight
variable {ι : Type*} {C : Fan m ι} (F : Tight K D a r s)
include F

theorem tilt_clear (p : V (m+2)) {i : ι} {k : V m}
    (hk : ∀ y ∈ C.cell i, y ≠ 0 → 0 < ⟪k,y⟫) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ y ∈ remain K r k t, H y ∈ C.cell i →
      r ≤ Z y → slack y + Z p*(Z y-r) ≠ 0 := by
  let Q := {y ∈ K | H y ∈ C.cell i ∧ r ≤ Z y ∧ slack y + Z p*(Z y-r) = 0}
  have hq : IsCompact Q := F.compact.inter_right
    (((C.closed i).preimage continuous_H).inter ((isClosed_le continuous_const continuous_Z).inter
      (isClosed_eq (continuous_slack.add (continuous_const.mul
        (continuous_Z.sub continuous_const))) continuous_const)))
  let P := fun (t : ℝ) (y : V (m+2)) =>
    tilt k t y ≤ wall r t ∧ |B y| + ⟪k,H y⟫ ≤ 2*r*t
  have hc : IsClosed {q : ℝ × V (m+2) | P q.1 q.2} := by
    have hl : Continuous (fun q : ℝ × V (m+2) => tilt k q.1 q.2) := by
      unfold tilt
      fun_prop
    have hw : Continuous (wall r) := by unfold wall; fun_prop
    exact (isClosed_le hl (hw.comp continuous_fst)).inter
      (isClosed_le ((continuous_B.comp continuous_snd).abs.add
        (continuous_const.inner (continuous_H.comp continuous_snd)))
        (continuous_const.mul continuous_fst))
  have h0 : ∀ y ∈ Q, ¬ P 0 y := by
    intro y hy h
    have hz : Z y = r := le_antisymm (by simpa [tilt,wall] using h.1) hy.2.2.1
    have hh : High r y := ⟨hz,by simpa [hz] using hy.2.2.2⟩
    have hd : |B y| + ⟪k,H y⟫ ≤ 0 := by simpa using h.2
    by_cases he : H y = 0
    · rw [he,inner_zero_right,add_zero] at hd
      exact F.high_ne hh (hd.trans_lt F.spos) he
    · exact (not_le_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg _) (hk _ hy.2.1 he))) hd
  filter_upwards [persist_closed (P := P) hq hc h0] with t ht
  intro t0 y hy cy hz he
  exact ht y ⟨hy.1,cy,hz,he⟩ ⟨hy.2,tilt_limit t0 hz hy.2⟩

variable [Fintype ι]

theorem present (hsep : Separated K a r C) (ha : Axial K a r) :
    Covered (Fintype.card ι + 2) D K := by
  obtain ⟨p,hp,hl,h0⟩ := ha
  obtain ⟨i,hi,k,hk,haxis⟩ := C.first_axis
  obtain ⟨t,ht,hts,hclear⟩ := small_pos ((small_tilt F.spos r).and
    (F.tilt_clear p (C := C) (i := i) haxis))
  refine Covered.attach (tilt k t) (Subset.refl K) (F.tilt_caps hk ht) ?_
  apply C.thicken (F.compact_remain k t) H continuous_H i hi
  · refine F.safe_if (C := C) (i := i) (fun _ hx => hx.1.1) (fun _ hx => hx.2) ?_
    intro x hx y hy hz h
    have he := F.above hsep hp hl h0 hx.1.1 hy.1.1 (i := i) hx.2 hy.2 hz
      (F.inside ht hts hy.1) h
    exact hclear ht _ hy.1 hy.2 hz he.2
  · intro j
    refine F.safe_if (C := C) (i := j) (fun _ hx => hx.1.1) (fun _ hx => hx.2.1) ?_
    intro x hx y hy hz h
    have he := F.above hsep hp hl h0 hx.1.1 hy.1.1 (i := j) hx.2.1 hy.2.1 hz
      (F.inside ht hts hy.1) h
    exact hx.2.2 he.1

/-- A diameter pair of contacts saves one label in all dimensions. -/
theorem cover (C : Fan m ι) (hp : ∀ i, Pieces (C.cell i)) :
    Covered (Fintype.card ι + 2) D K := by
  obtain ⟨R,hR⟩ := F.separate C hp
  by_cases h : Axial K a r
  · exact F.present hR h
  · exact F.absent hR h

end Tight

end

/-! ## VI. The concrete bounds and the horizontal cover in Section 5 -/

/-! ### 35. Placing the two contacts and returning to the input -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

theorem BallData.move (h : BallData K D) (R : V (m+2) ≃ₗᵢ[ℝ] V (m+2)) :
    BallData (R '' K) D := by
  refine ⟨h.compact.image R.continuous,?_,?_,h.pos,h.two⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [R.norm_map]
    exact h.bound x hx
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [R.isometry.dist_eq]
    exact h.distance _ hx _ hy

theorem BallData.back {n : ℕ} (h : BallData K D)
    (R : V (m+2) ≃ₗᵢ[ℝ] V (m+2)) (hc : Covered n D (R '' K)) :
    Covered n D K :=
  hc.pull h.compact R R.continuous (mapsTo_image _ _)
    (fun x _ y _ ht => (R.isometry.dist_eq x y) ▸ ht)

theorem BallData.orient (h : BallData K D) (hD : D < 2)
    {p q} (hp : p ∈ K) (hq : q ∈ K) (hp1 : ‖p‖ = 1) (hq1 : ‖q‖ = 1)
    (hneg : 0 < -⟪p,q⟫) :
    ∃ (R : V (m+2) ≃ₗᵢ[ℝ] V (m+2)) (a r s : ℝ),
      Frame (R '' K) D a r s ∧ s^2-r^2 = -⟪p,q⟫ ∧ s^2-r^2 ≤ a := by
  let b := -⟪p,q⟫
  let a := (D^2 - 2)/2
  have hd : D^2 = 2+2*a := by unfold a; ring
  have ha : a < 1 := by nlinarith only [hd,hD,h.pos]
  have he := (sq_le_sq₀ dist_nonneg h.pos.le).mpr (h.distance _ hp _ hq)
  rw [dist_eq_norm,norm_sub_sq_real,hp1,hq1,hd] at he
  have hba : b ≤ a := by unfold b; linarith only [he]
  have hb : b < 1 := hba.trans_lt ha
  have hb0 : 0 < b := hneg
  let r := Real.sqrt ((1-b)/2)
  let s := Real.sqrt ((1+b)/2)
  have rp : 0 < r := Real.sqrt_pos_of_pos (by linarith)
  have sp : 0 < s := Real.sqrt_pos_of_pos (by linarith)
  have r2 : r^2 = (1-b)/2 := Real.sq_sqrt (by linarith)
  have s2 : s^2 = (1+b)/2 := Real.sq_sqrt (by linarith)
  have h1 : r^2+s^2 = 1 := by linarith only [r2,s2]
  have h2 : s^2-r^2 = b := by rw [r2,s2]; ring
  let u := join3 r s (0 : V m)
  let v := join3 r (-s) (0 : V m)
  have hu : ‖u‖ = 1 := by
    have h' : ‖u‖ ^ 2 = 1 := by simp [u,join_norm,h1]
    nlinarith only [h',norm_nonneg u]
  have hv : ‖v‖ = 1 := by
    have h' : ‖v‖ ^ 2 = 1 := by simp [v,join_norm,h1]
    nlinarith only [h',norm_nonneg v]
  have hi : ⟪p,q⟫ = ⟪u,v⟫ := by
    simp only [u,v,join_inner,Z_join,B_join,inner_zero_left]
    unfold b at h2
    linarith only [h2]
  obtain ⟨R,hp',hq'⟩ := place_pair (hp1.trans hu.symm) (hq1.trans hv.symm) hi
  exact ⟨R,a,r,s,⟨h.move R,hb0.trans_le hba,ha,rp,sp,h1,hd,
    ⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩,h2,h2.trans_le hba⟩

end

/-! ### 36. Combining the cases for finitely generated cells -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

variable {ι : Type*} [Fintype ι]

theorem wide_eighth (hd : m+2 ≤ 8) {p q : V (m+2)}
    (h : 1 ≤ (Module.finrank ℝ (V (m+2)) : ℝ) * (-⟪p,q⟫)) : 1/8 ≤ -⟪p,q⟫ := by
  have h0 : 0 ≤ -⟪p,q⟫ := by
    by_contra! hl
    have aux := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (V (m+2)))) hl.le
    linarith only [aux,h]
  have hn : (Module.finrank ℝ (V (m+2)) : ℝ) ≤ 8 := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hd
  linarith only [h,mul_le_mul_of_nonneg_right hn h0]

/-- The polyhedral two-contact bound, before choosing the horizontal cover. -/
theorem fromFan (hd : m+2 ≤ 8) (C : Fan m ι) (hc : m ≤ Fintype.card ι)
    (hp : ∀ i, Pieces (C.cell i)) {S : Set (V (m+2))}
    (hb : Bornology.IsBounded S) (hdiam : 0 < diam S) :
    PartitionBound (Fintype.card ι + 3) S := by
  apply reduce_to_ball (by omega) _ hb hdiam
  intro K D h p hKp q hKq hp1 hq1 hw
  rcases h.two.eq_or_lt with h2|h2
  · exact (antipodes h h2).mono (by omega) Subset.rfl
  have hlo := wide_eighth hd hw
  obtain ⟨R,a,r,s,F,he,hba⟩ := h.orient h2 hKp hKq hp1 hq1 (by linarith only [hlo])
  apply h.back R
  rcases hba.eq_or_lt with ha|ha
  · have Ht : Tight (R '' K) D a r s := ⟨F,by linarith only [ha]⟩
    exact (Ht.cover C hp).mono (by omega) Subset.rfl
  · exact F.shorter C (hlo.trans_eq he.symm) ha

/-- The two-cap conclusion for a diameter pair of unit contacts has
no upper bound on the dimension. -/
theorem fromDiameterPair (C : Fan m ι) (hc : m+1 ≤ Fintype.card ι)
    (hpoly : ∀ i, Pieces (C.cell i)) (h : BallData K D)
    {p q} (hp : p ∈ K) (hq : q ∈ K) (hp1 : ‖p‖ = 1) (hq1 : ‖q‖ = 1)
    (hd : dist p q = D) (hg : 2 < D^2) : Covered (Fintype.card ι+2) D K := by
  rcases h.two.eq_or_lt with h2|h2
  · exact (antipodes h h2).mono (by omega) Subset.rfl
  have hd' := congrArg (fun z : ℝ => z^2) hd
  simp only [dist_eq_norm,norm_sub_sq_real,hp1,hq1] at hd'
  obtain ⟨R,a,r,s,F,he,_⟩ := h.orient h2 hp hq hp1 hq1 (by linarith only [hd',hg])
  have ht : Tight (R '' K) D a r s := ⟨F,by linarith only [he,hd',F.diam_sq]⟩
  exact h.back R (ht.cover C hpoly)

end

/-! ### 37. Closed orthants in the four smaller dimensions -/

section
set_option maxHeartbeats 200000

/-- The Boolean value true represents a minus sign. -/
noncomputable def sign (b : Bool) : ℝ := if b then -1 else 1

abbrev Signs (m : ℕ) := Fin m → Bool
variable {m : ℕ}

noncomputable def signed (σ : Signs m) (i : Fin m) : V m →ₗ[ℝ] ℝ :=
  sign (σ i) • (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

noncomputable def mag (σ : Signs m) (x : V m) (i : Fin m) : ℝ := signed σ i x

theorem mag_eq (σ : Signs m) (x : V m) (i : Fin m) :
    mag σ x i = sign (σ i) * x i := rfl

noncomputable def Fits (σ : Signs m) (x : V m) := ∀ i, 0 ≤ mag σ x i

theorem fits_poly (σ : Signs m) : Poly (Fits σ) :=
  Poly.all (F := fun i x => 0 ≤ signed σ i x) fun i => Poly.nonneg (signed σ i)

theorem fits_some (x : V m) : ∃ σ, Fits σ x := by
  classical
  refine ⟨fun i => decide (x i < 0),fun i => ?_⟩
  by_cases h : x i < 0
  · simp [mag_eq,sign,h,h.le]
  · simp [mag_eq,sign,h,le_of_not_gt h]

theorem aligned {σ τ : Signs m} {i : Fin m} (x y : V m) (h : σ i = τ i) :
    x i*y i = mag σ x i*mag τ y i := by
  rw [mag_eq,mag_eq,h]
  cases τ i <;> simp [sign]

theorem opposite {σ τ : Signs m} {i : Fin m} (x y : V m) (h : σ i ≠ τ i) :
    x i*y i = -(mag σ x i*mag τ y i) := by
  rw [mag_eq,mag_eq]
  cases hx : σ i <;> cases hy : τ i <;> simp [sign,hx,hy] at h ⊢

theorem penalty {σ τ : Signs m} {x y : V m} (hx : Fits σ x) (hy : Fits τ y) (i : Fin m) :
    -(mag σ x i*mag τ y i) ≤ x i*y i := by
  by_cases h : σ i = τ i
  · rw [aligned x y h]
    exact neg_le_self (mul_nonneg (hx i) (hy i))
  · exact (opposite x y h).symm.le

noncomputable def orthants (m : ℕ) : Fan m (Signs m) where
  cell σ := {x | Fits σ x}
  closed σ := (fits_poly σ).closed
  covers x := fits_some x
  scale σ _ hx _ ht := (fits_poly σ).pieces.scale hx ht
  acute σ x hx y hy := by
    rw [inner_V]
    apply Finset.sum_nonneg
    intro i _
    rw [aligned (σ := σ) (τ := σ) (i := i) x y rfl]
    exact mul_nonneg (hx i) (hy i)

theorem count_signs (m : ℕ) : Fintype.card (Signs m) = 2^m := by
  simp [Signs,Fintype.card_fun]

theorem orthant_bound (hd : m+2 ≤ 8) {S : Set (V (m+2))}
    (hb : Bornology.IsBounded S) (hdiam : 0 < diam S) :
    PartitionBound (2^m+3) S := by
  have h : m ≤ Fintype.card (Signs m) := by
    rw [count_signs]
    exact (Nat.lt_two_pow_self).le
  rw [← count_signs]
  exact fromFan hd (orthants m) h (fun i => (fits_poly i).pieces) hb hdiam

end

/-! ### 38. Sign parity and the count of 44 labels -/

section
set_option maxHeartbeats 200000

namespace Six
abbrev I := Fin 6
abbrev Word6 := Signs 6

noncomputable def off (i : I) := Finset.univ.erase i

@[simp] theorem off_size (i : I) : (off i).card = 5 := by
  simp [off,Finset.card_erase_of_mem]

@[simp] theorem mem_off {i j : I} : j ∈ off i ↔ j ≠ i := by simp [off]

noncomputable def flip (σ : Word6) (i : I) : Word6 := fun j => if j = i then !(σ j) else σ j

@[simp] theorem flip_self (σ : Word6) (i : I) : flip σ i i = !(σ i) := by simp [flip]
theorem flip_ne (σ : Word6) {i j : I} (h : j ≠ i) : flip σ i j = σ j := by simp [flip,h]
@[simp] theorem flip_twice (σ : Word6) (i : I) : flip (flip σ i) i = σ := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

noncomputable def parity (σ : Word6) := ∏ i, sign (σ i)

theorem parity_cases (σ : Word6) : parity σ = 1 ∨ parity σ = -1 := by
  have h : parity σ * parity σ = 1 := by
    unfold parity
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases σ i <;> norm_num [sign]
  exact (mul_eq_zero.mp (show (parity σ-1)*(parity σ-(-1)) = 0 by linarith only [h])).imp
    sub_eq_zero.mp sub_eq_zero.mp

theorem parity_flip (σ : Word6) (i : I) : parity (flip σ i) = -parity σ := by
  have h : ∏ j ∈ off i, sign (flip σ i j) = ∏ j ∈ off i, sign (σ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flip_ne _ (mem_off.mp hj)]
  unfold off at h
  unfold parity
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => sign (σ j)) (Finset.mem_univ i),
    h,flip_self]
  cases σ i <;> simp [sign]

/-- Two odd sign choices agreeing on the distinguished axis also agree
at some other coordinate. Otherwise exactly five signs change. -/
theorem another {σ τ : Word6} {i : I} (hs : parity σ = -1) (ht : parity τ = -1)
    (he : σ i = τ i) : ∃ j ∈ off i, σ j = τ j := by
  by_contra! h
  have hh : ∏ j ∈ off i, sign (σ j) = -(∏ j ∈ off i, sign (τ j)) := by
    calc
      _ = ∏ j ∈ off i, -sign (τ j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hj' := h j hj
        cases h1 : σ j <;> cases h2 : τ j <;> simp [sign,h1,h2] at hj' ⊢
      _ = _ := by rw [Finset.prod_neg,off_size]; ring
  have hc : parity σ = -parity τ := by
    unfold off at hh
    unfold parity
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => sign (τ j)) (Finset.mem_univ i),he,hh,mul_neg]
  linarith only [hs,ht,hc]

abbrev EvenWord := {σ : Word6 // parity σ = 1}
abbrev Label := (I × Bool) ⊕ EvenWord

theorem even_count : Fintype.card EvenWord = 32 := by
  let e : EvenWord ≃ {σ : Word6 // ¬ parity σ = 1} :=
    { toFun := fun σ => ⟨flip σ.1 0, by rw [parity_flip,σ.2]; norm_num⟩
      invFun := fun σ => ⟨flip σ.1 0, by
        rw [parity_flip,(parity_cases σ.1).resolve_left σ.2,neg_neg]⟩
      left_inv := fun σ => Subtype.ext (flip_twice σ.1 0)
      right_inv := fun σ => Subtype.ext (flip_twice σ.1 0) }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype_compl (fun σ : Word6 => parity σ = 1)] at h
  have ht : Fintype.card Word6 = 64 := count_signs 6
  change Fintype.card EvenWord = Fintype.card Word6 - Fintype.card EvenWord at h
  omega

theorem count : Fintype.card Label = 44 := by
  rw [Fintype.card_sum,Fintype.card_prod,even_count]
  simp [I]

end Six

end

/-! ### 39. The axis and word rules with all ties -/

section
set_option maxHeartbeats 200000

namespace Six
variable {σ τ : Word6} {i j k : I} {x y : V 6}

noncomputable def total (X : I → ℝ) (i : I) := ∑ l ∈ off i, X l

noncomputable def tax (σ : Word6) : ℝ := if parity σ = 1 then 0 else 3

theorem tax_even (h : parity σ = 1) : tax σ = 0 := if_pos h
theorem tax_odd (h : parity σ = -1) : tax σ = 3 := if_neg (by rw [h]; norm_num)
theorem tax_le (σ : Word6) : tax σ ≤ 3 := by unfold tax; split <;> norm_num

noncomputable def output (σ : Word6) (j : I) : Word6 :=
  if parity σ = 1 then σ else flip σ j

theorem out_even (h : parity σ = 1) : output σ j = σ := if_pos h
theorem out_odd (h : parity σ = -1) : output σ j = flip σ j :=
  if_neg (by rw [h]; norm_num)

theorem output_parity (σ : Word6) (j : I) : parity (output σ j) = 1 := by
  rcases parity_cases σ with h|h
  · rwa [out_even h]
  · rw [out_odd h,parity_flip,h,neg_neg]

structure MinSign (σ : Word6) (j : I) (x : V 6) : Prop where
  fits : Fits σ x
  least : ∀ i, mag σ x j ≤ mag σ x i

noncomputable def excess (σ : Word6) (j i : I) (x : V 6) :=
  total (mag σ x) i - tax σ * mag σ x j

noncomputable def Axis (i : I) (b : Bool) (x : V 6) :=
  ∃ (σ : Word6) (j : I), σ i = b ∧ MinSign σ j x ∧ excess σ j i x ≤ mag σ x i

noncomputable def Balanced (σ : Word6) (j : I) (x : V 6) :=
  ∀ i, mag σ x i ≤ excess σ j i x

noncomputable def Word (ρ : EvenWord) (x : V 6) :=
  ∃ σ j, output σ j = ρ.val ∧ MinSign σ j x ∧ Balanced σ j x

noncomputable def cell (l : Label) (x : V 6) : Prop :=
  Sum.elim (fun t => Axis t.1 t.2) Word l x

theorem covers (x : V 6) : ∃ l, cell l x := by
  classical
  obtain ⟨σ,hs⟩ := fits_some x
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (mag σ x) Finset.univ_nonempty
  have hm : MinSign σ j x := ⟨hs,fun i => hj i (Finset.mem_univ _)⟩
  by_cases ha : ∃ i, excess σ j i x ≤ mag σ x i
  · obtain ⟨i,hi⟩ := ha
    exact ⟨.inl (i,σ i),show Axis i (σ i) x from ⟨σ,j,rfl,hm,hi⟩⟩
  · refine ⟨.inr ⟨output σ j,output_parity _ _⟩,
      show Word _ x from ⟨σ,j,rfl,hm,?_⟩⟩
    exact fun i => le_of_not_ge (fun h => ha ⟨i,h⟩)

theorem poly_min (σ : Word6) (j : I) : Poly (MinSign σ j) := by
  apply ((fits_poly σ).and (Poly.all (F := fun i x => signed σ j x ≤ signed σ i x)
    fun i => Poly.le _ _)).iff
  exact fun x => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.fits,h.least⟩⟩

noncomputable def threshold (σ : Word6) (j i : I) : V 6 →ₗ[ℝ] ℝ :=
  (∑ l ∈ off i, signed σ l) - tax σ • signed σ j

theorem threshold_eq (σ : Word6) (j i : I) (x : V 6) :
    threshold σ j i x = excess σ j i x := by
  simp only [threshold,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,excess,total,mag]

theorem poly_cell (l : Label) : Poly (cell l) := by
  rcases l with ⟨i,b⟩|ρ
  · change Poly (Axis i b)
    unfold Axis
    refine Poly.some fun σ => Poly.some fun j =>
      (Poly.pure _).and ((poly_min σ j).and ?_)
    exact (Poly.le (threshold σ j i) (signed σ i)).iff fun x => by rw [threshold_eq]; rfl
  · change Poly (Word ρ)
    unfold Word Balanced
    refine Poly.some fun σ => Poly.some fun j =>
      (Poly.pure _).and ((poly_min σ j).and (Poly.all fun i => ?_))
    exact (Poly.le (signed σ i) (threshold σ j i)).iff fun x => by rw [threshold_eq]; rfl

end Six

end

/-! ### 40. Dominance and remainder sums -/

section
set_option maxHeartbeats 200000

namespace Six
variable {σ τ : Word6} {i j k : I} {x y : V 6}

noncomputable def rest (σ : Word6) (x : V 6) (j i : I) :=
  ∑ l ∈ off i, (mag σ x l - mag σ x j)

theorem total_rest (σ : Word6) (x : V 6) (j i : I) :
    total (mag σ x) i = 5*mag σ x j + rest σ x j i := by
  simp only [total,rest,Finset.sum_sub_distrib,Finset.sum_const,off_size,nsmul_eq_mul]
  norm_num

theorem MinSign.rest_pos (h : MinSign σ j x) (i : I) : 0 ≤ rest σ x j i :=
  Finset.sum_nonneg fun l _ => sub_nonneg.mpr (h.least l)

theorem MinSign.rest_le (h : MinSign σ j x) {l : I} (hl : l ∈ off i) :
    mag σ x l - mag σ x j ≤ rest σ x j i :=
  Finset.single_le_sum (f := fun k => mag σ x k - mag σ x j)
    (fun k _ => sub_nonneg.mpr (h.least k)) hl

theorem axis_size (h : MinSign σ j x) (he : excess σ j i x ≤ mag σ x i) :
    2*mag σ x j + rest σ x j i ≤ mag σ x i := by
  rw [excess,total_rest] at he
  linarith only [he,mul_le_mul_of_nonneg_right (tax_le σ) (h.fits j)]

theorem axis_max (h : MinSign σ j x) (he : excess σ j i x ≤ mag σ x i)
    {l : I} (hl : l ∈ off i) : mag σ x l ≤ mag σ x i := by
  linarith only [h.rest_le hl,axis_size h he,h.fits j]

theorem off_upper (hx : MinSign σ j x) (hy : MinSign τ k y) (i : I) :
    (∑ l ∈ off i, mag σ x l * mag τ y l) ≤
      5*mag σ x j*mag τ y k + mag τ y k * rest σ x j i +
        mag σ x j * rest τ y k i + rest σ x j i * rest τ y k i := by
  let X := mag σ x
  let Y := mag τ y
  let M := rest τ y k i
  have he : ∀ l ∈ off i, X l * Y l ≤ X j*Y k + Y k*(X l-X j) +
      X j*(Y l-Y k) + (X l-X j)*M := by
    intro l hl
    have h : Y l - Y k ≤ M := hy.rest_le hl
    have h' : 0 ≤ X l - X j := sub_nonneg.mpr (hx.least l)
    linarith only [mul_le_mul_of_nonneg_left h h']
  have h := Finset.sum_le_sum he
  simp only [Finset.sum_add_distrib,Finset.sum_const,off_size,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul] at h
  change (∑ l ∈ off i, X l*Y l) ≤ 5*X j*Y k + Y k*rest σ x j i + X j*M + rest σ x j i*M
  norm_num only [Nat.cast_ofNat] at h
  rw [mul_assoc (5:ℝ)]
  exact h

theorem split_dot (x y : V 6) (i : I) :
    ⟪x,y⟫ = (∑ l ∈ off i, x l*y l) + x i*y i := by
  rw [inner_V]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm

end Six

end

/-! ### 41. Nonnegative products on signed axes -/

section
set_option maxHeartbeats 200000

namespace Six
variable {σ τ : Word6} {i j k : I} {x y : V 6}

theorem axis_even (hx : MinSign σ j x) (hy : MinSign τ k y)
    (ex : excess σ j i x ≤ mag σ x i) (ey : excess τ k i y ≤ mag τ y i)
    (hs : parity σ = 1) (hi : σ i = τ i) : 0 ≤ ⟪x,y⟫ := by
  have he : ∀ l ∈ off i, -(x l*y l) ≤ mag σ x l * mag τ y i := by
    intro l hl
    have h := mul_le_mul_of_nonneg_left (axis_max hy ey hl) (hx.fits l)
    linarith only [h,penalty hx.fits hy.fits l]
  have h := Finset.sum_le_sum he
  rw [Finset.sum_neg_distrib,← Finset.sum_mul] at h
  rw [excess,tax_even hs,zero_mul,sub_zero,total] at ex
  rw [split_dot x y i,aligned x y hi]
  linarith only [h,mul_le_mul_of_nonneg_right ex (hy.fits i)]

theorem odd_rebate (hx : MinSign σ j x) (hy : MinSign τ k y)
    (hs : parity σ = -1) (ht : parity τ = -1) (hi : σ i = τ i) :
    2*mag σ x j*mag τ y k ≤
      (∑ l ∈ off i, x l*y l) + ∑ l ∈ off i, mag σ x l * mag τ y l := by
  obtain ⟨l,hl,hagree⟩ := another hs ht hi
  have h : ∀ l ∈ off i, 0 ≤ x l*y l + mag σ x l * mag τ y l :=
    fun l _ => by linarith only [penalty hx.fits hy.fits l]
  have he := Finset.single_le_sum h hl
  rw [aligned x y hagree,Finset.sum_add_distrib] at he
  have h1 := mul_le_mul (hx.least l) (hy.least l) (hy.fits k) (hx.fits l)
  linarith only [he,h1]

theorem axis_odd (hx : MinSign σ j x) (hy : MinSign τ k y)
    (ex : excess σ j i x ≤ mag σ x i) (ey : excess τ k i y ≤ mag τ y i)
    (hs : parity σ = -1) (ht : parity τ = -1) (hi : σ i = τ i) :
    0 ≤ ⟪x,y⟫ := by
  have h1 := mul_le_mul (axis_size hx ex) (axis_size hy ey)
    (add_nonneg (mul_nonneg (by norm_num) (hy.fits k)) (hy.rest_pos i)) (hx.fits i)
  rw [split_dot x y i,aligned x y hi]
  linarith only [h1,off_upper hx hy i,odd_rebate hx hy hs ht hi,
    mul_nonneg (hx.fits j) (hy.fits k),mul_nonneg (hx.fits j) (hy.rest_pos i),
    mul_nonneg (hy.fits k) (hx.rest_pos i)]

theorem axis_acute {b : Bool} (hx : Axis i b x) (hy : Axis i b y) : 0 ≤ ⟪x,y⟫ := by
  obtain ⟨σ,j,hσ,hx,ex⟩ := hx
  obtain ⟨τ,k,hτ,hy,ey⟩ := hy
  have hi := hσ.trans hτ.symm
  rcases parity_cases σ with hs|hs
  · exact axis_even hx hy ex ey hs hi
  rcases parity_cases τ with ht|ht
  · rw [real_inner_comm]
    exact axis_even hy hx ey ex ht hi.symm
  exact axis_odd hx hy ex ey hs ht hi

end Six

end

/-! ### 42. One or two changes of sign -/

section
set_option maxHeartbeats 200000

namespace Six
variable {σ τ : Word6} {i j k : I} {x y : V 6}

theorem same_word (hx : Fits σ x) (hy : Fits τ y) (h : σ = τ) :
    0 ≤ ⟪x,y⟫ := by
  subst τ
  rw [inner_V]
  apply Finset.sum_nonneg
  intro i _
  rw [aligned (σ := σ) (τ := σ) (i := i) x y rfl]
  exact mul_nonneg (hx i) (hy i)

theorem one_flip (hx : MinSign σ j x) (hy : MinSign τ k y)
    (bs : Balanced σ j x) (hs : parity σ = 1) (he : σ = flip τ k) :
    0 ≤ ⟪x,y⟫ := by
  have h : ∀ l ∈ off k, mag σ x l * mag τ y k ≤ x l * y l := by
    intro l hl
    have hh : σ l = τ l := by rw [he,flip_ne τ (mem_off.mp hl)]
    rw [aligned x y hh]
    exact mul_le_mul_of_nonneg_left (hy.least l) (hx.fits l)
  have h' := Finset.sum_le_sum h
  rw [← Finset.sum_mul] at h'
  have h1 := bs k
  rw [excess,tax_even hs,zero_mul,sub_zero,total] at h1
  rw [split_dot x y k]
  linarith only [h',mul_le_mul_of_nonneg_right h1 (hy.fits k),penalty hx.fits hy.fits k]

/-- Charge a possible sign disagreement at each of j and k. On the other
four coordinates the product of the two nonnegative surpluses is discarded. -/
theorem two_flip_point (hx : MinSign σ j x) (hy : MinSign τ k y)
    (hjk : j ≠ k) (he : flip σ j = flip τ k) (l : I) :
    mag τ y k * mag σ x l + mag σ x j * mag τ y l - mag σ x j * mag τ y k -
      (if l = j then 2*mag σ x j*mag τ y j else 0) -
      (if l = k then 2*mag σ x k*mag τ y k else 0) ≤ x l*y l := by
  by_cases h1 : l = j
  · subst l
    rw [if_pos rfl,if_neg hjk]
    linarith only [penalty hx.fits hy.fits j]
  by_cases h2 : l = k
  · subst l
    rw [if_neg hjk.symm,if_pos rfl]
    linarith only [penalty hx.fits hy.fits k]
  have ha : σ l = τ l := by
    have h := congrFun he l
    rwa [flip_ne _ h1,flip_ne _ h2] at h
  rw [if_neg h1,if_neg h2,aligned x y ha]
  linarith only [mul_nonneg (sub_nonneg.mpr (hx.least l)) (sub_nonneg.mpr (hy.least l))]

theorem balance_full (hb : Balanced σ j x) (hs : parity σ = -1) (i : I) :
    2*mag σ x i + 3*mag σ x j ≤ ∑ l, mag σ x l := by
  have h := hb i
  rw [excess,tax_odd hs,total,off] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith only [h]

theorem two_flip (hx : MinSign σ j x) (hy : MinSign τ k y)
    (bs : Balanced σ j x) (bt : Balanced τ k y)
    (hs : parity σ = -1) (ht : parity τ = -1)
    (hjk : j ≠ k) (he : flip σ j = flip τ k) :
    0 ≤ ⟪x,y⟫ := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun l _ => two_flip_point hx hy hjk he l)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum] at h
  norm_num only [I,Nat.cast_ofNat] at h
  rw [inner_V]
  linarith only [h,mul_le_mul_of_nonneg_left (balance_full bs hs k) (hy.fits k),
    mul_le_mul_of_nonneg_left (balance_full bt ht j) (hx.fits j)]

end Six

end

/-! ### 43. The 44 cones and the five explicit partition theorems -/

section
set_option maxHeartbeats 200000

namespace Six
variable {σ τ : Word6} {i j k : I} {x y : V 6}

theorem word_acute {ρ : EvenWord} (hx : Word ρ x) (hy : Word ρ y) :
    0 ≤ ⟪x,y⟫ := by
  obtain ⟨σ,j,hσ,hx,ex⟩ := hx
  obtain ⟨τ,k,hτ,hy,ey⟩ := hy
  have he := hσ.trans hτ.symm
  rcases parity_cases σ with hs|hs <;> rcases parity_cases τ with ht|ht
  · rw [out_even hs,out_even ht] at he
    exact same_word hx.fits hy.fits he
  · rw [out_even hs,out_odd ht] at he
    exact one_flip hx hy ex hs he
  · rw [out_odd hs,out_even ht] at he
    rw [real_inner_comm]
    exact one_flip hy hx ey ht he.symm
  · rw [out_odd hs,out_odd ht] at he
    by_cases hjk : j = k
    · subst k
      have h := congrArg (fun w => flip w j) he
      simp only [flip_twice] at h
      exact same_word hx.fits hy.fits h
    exact two_flip hx hy ex ey hs ht hjk he

/-- The 44 closed horizontal cells. -/
noncomputable def fan : Fan 6 Label where
  cell i := {x | cell i x}
  closed i := (poly_cell i).closed
  covers x := covers x
  scale i _ hx _ ht := (poly_cell i).pieces.scale hx ht
  acute i x hx y hy := by
    rcases i with ⟨i,b⟩|ρ
    · exact axis_acute (i := i) (b := b) hx hy
    · exact word_acute (ρ := ρ) hx hy

theorem pieces (i : Label) : Pieces (fan.cell i) := (poly_cell i).pieces

end Six

/-- The main result for arbitrary bounded sets, with strict diameters
on the actual fibers of a single coloring. -/
theorem borsuk8 {S : Set (EuclideanSpace ℝ (Fin 8))}
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    PartitionBound 47 S := by
  have h := fromFan (by decide) Six.fan (by rw [Six.count]; decide) Six.pieces hb hd
  rwa [Six.count] at h

theorem borsuk4 {S : Set (V 4)} (hb : Bornology.IsBounded S) (hd : 0 < diam S) :
    PartitionBound 7 S := orthant_bound (m := 2) (by decide) hb hd

theorem borsuk5 {S : Set (V 5)} (hb : Bornology.IsBounded S) (hd : 0 < diam S) :
    PartitionBound 11 S := orthant_bound (m := 3) (by decide) hb hd

theorem borsuk6 {S : Set (V 6)} (hb : Bornology.IsBounded S) (hd : 0 < diam S) :
    PartitionBound 19 S := orthant_bound (m := 4) (by decide) hb hd

theorem borsuk7 {S : Set (V 7)} (hb : Bornology.IsBounded S) (hd : 0 < diam S) :
    PartitionBound 35 S := orthant_bound (m := 5) (by decide) hb hd

end

/-! ## VII. The proportional gap, contact variant and endpoints -/

/-! ### 44. Ultralimits in a compact ambient ball -/

section
set_option maxHeartbeats 200000

section Limits
variable {E J : Type*} [MetricSpace E]

/-- The set of all ultralimits of selections. We need only one direction
of Hausdorff approximation, which is proved directly from compactness. -/
noncomputable def limitSet (U : Ultrafilter J) (A : J → Set E) : Set E :=
  {x | ∃ f : J → E, (∀ᶠ i in (U : Filter J), f i ∈ A i) ∧
    Tendsto f (U : Filter J) (𝓝 x)}

theorem limit_distance {U : Ultrafilter J} {A : J → Set E} {r : ℝ}
    (h : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ r) :
    ∀ x ∈ limitSet U A, ∀ y ∈ limitSet U A, dist x y ≤ r := by
  rintro x ⟨f,hf,tx⟩ y ⟨g,hg,ty⟩
  apply le_of_tendsto (tx.dist ty)
  filter_upwards [hf,hg] with i hi hj
  exact h i _ hi _ hj

theorem limit_approx [Nonempty E] {B : Set E} (hb : IsCompact B)
    (U : Ultrafilter J) (A : J → Set E) (ha : ∀ i, A i ⊆ B)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (U : Filter J), ∀ x ∈ A i, ∃ y ∈ limitSet U A, dist x y < ε := by
  classical
  by_contra h
  have hf := Ultrafilter.eventually_not.mpr h
  let bad := fun i x => x ∈ A i ∧ ∀ y ∈ limitSet U A, ε ≤ dist x y
  have he' : ∀ᶠ i in (U : Filter J), ∃ x, bad i x := by
    filter_upwards [hf] with i hi
    push_neg at hi
    exact hi
  have hsel : ∀ i, ∃ x, (∃ z, bad i z) → bad i x := by
    intro i
    by_cases hv : ∃ z, bad i z
    · exact ⟨hv.choose,fun _ => hv.choose_spec⟩
    · exact ⟨Classical.arbitrary E,fun h' => (hv h').elim⟩
  choose f hchoose using hsel
  have hbad : ∀ᶠ i in (U : Filter J), bad i (f i) := he'.mono hchoose
  have hA : ∀ᶠ i in (U : Filter J), f i ∈ A i := hbad.mono fun _ h' => h'.1
  have hm : (Ultrafilter.map f U : Filter E) ≤ 𝓟 B := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hA.mono fun i hi => ha i hi
  obtain ⟨x,_,hlim⟩ := hb.ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at hlim
  have ht : Tendsto f (U : Filter J) (𝓝 x) := hlim
  have hx : x ∈ limitSet U A := ⟨f,hA,ht⟩
  obtain ⟨i,hb',hi⟩ := (hbad.and (Metric.tendsto_nhds.mp ht ε he)).exists
  exact (not_le_of_gt hi) (hb'.2 x hx)

end Limits

end

/-! ### 45. A common bound on normalized diameters -/

section
set_option maxHeartbeats 200000

section Uniformity
variable {E : Type*} [MetricSpace E] {n : ℕ}

noncomputable def Thin (n : ℕ) (r : ℝ) (A : Set E) :=
  ∃ c : E → Fin n, ∀ x ∈ A, ∀ y ∈ A, c x = c y → dist x y ≤ r

noncomputable def UnitSize (A : Set E) := ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1

theorem thin_of_unit (hn : 0 < n)
    (h : ∀ {S : Set E}, Bornology.IsBounded S → 0 < diam S → PartitionBound n S)
    {A : Set E} (ha : UnitSize A) : ∃ r : ℝ, r < 1 ∧ Thin n r A := by
  have hd := diam_le_of_forall_dist_le zero_le_one ha
  rcases lt_or_ge 0 (diam A) with hp|hp
  · have hb : Bornology.IsBounded A :=
      Metric.isBounded_iff.mpr ⟨1,fun {_} hx {_} hy => ha _ hx _ hy⟩
    obtain ⟨c,hc⟩ := h hb hp
    let B := fun i => {x ∈ A | c x = i}
    have hi : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    obtain ⟨i,_,him⟩ := Finset.univ.exists_max_image (fun i => diam (B i)) hi
    refine ⟨diam (B i),(hc i).trans_le hd,c,?_⟩
    intro x hx y hy he
    apply le_trans _ (him (c y) (Finset.mem_univ _))
    exact dist_le_diam_of_mem (hb.subset (show B (c y) ⊆ A from fun _ ht => ht.1))
      ⟨hx,he⟩ ⟨hy,rfl⟩
  · have hb : Bornology.IsBounded A :=
      Metric.isBounded_iff.mpr ⟨1,fun {_} hx {_} hy => ha _ hx _ hy⟩
    exact ⟨0,zero_lt_one,fun _ => ⟨0,hn⟩,fun _ hx _ hy _ => (dist_le_diam_of_mem hb hx hy).trans hp⟩

theorem Thin.nearby {A B : Set E} {r ε q : ℝ} (h : Thin n r B)
    (hnear : ∀ x ∈ A, ∃ y ∈ B, dist x y < ε) (hq : 2*ε+r ≤ q) : Thin n q A := by
  classical
  obtain ⟨c,hc⟩ := h
  have hf : ∀ x, ∃ y, x ∈ A → y ∈ B ∧ dist x y < ε := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨y,hy⟩ := hnear x hx
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun h' => (hx h').elim⟩
  choose f hsel using hf
  refine ⟨c ∘ f,?_⟩
  intro x hx y hy he
  have hx' := hsel x hx
  have hy' := hsel y hy
  apply (dist_triangle4_right x y (f x) (f y)).trans
  linarith only [hx'.2,hy'.2,hq,hc _ hx'.1 _ hy'.1 he]

/-- A strict bound on each input gives a common strict bound on the unit
family inside any one compact set, by compactness of ultralimits. -/
theorem common_unit [Nonempty E] (hn : 0 < n)
    (h : ∀ {S : Set E}, Bornology.IsBounded S → 0 < diam S → PartitionBound n S)
    {B : Set E} (hb : IsCompact B) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ A ⊆ B, UnitSize A → Thin n q A := by
  classical
  by_contra! bad
  have pick : ∀ t : ℝ, ∃ A ⊆ B, UnitSize A ∧ (0 < t → t < 1 → ¬ Thin n (1-t) A) := by
    intro t
    by_cases ht : 0 < t ∧ t < 1
    · obtain ⟨A,ha,hu,hb'⟩ := bad (1-t) (by linarith [ht.2]) (by linarith [ht.1])
      exact ⟨A,ha,hu,fun _ _ => hb'⟩
    · exact ⟨∅,empty_subset _,fun _ hx => hx.elim,fun h1 h2 => (ht ⟨h1,h2⟩).elim⟩
  choose A ha hu hbad using pick
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hle : (U : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have hu' : UnitSize (limitSet U A) := limit_distance hu
  obtain ⟨r,hr,hthin⟩ := thin_of_unit hn h hu'
  let ε := (1-r)/4
  have he : 0 < ε := by unfold ε; linarith
  have h0 : ∀ᶠ t in (U : Filter ℝ), 0 < t := hle self_mem_nhdsWithin
  have h1 : ∀ᶠ t in (U : Filter ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono (hle.trans nhdsWithin_le_nhds)
  have he' : ∀ᶠ t in (U : Filter ℝ), t < ε :=
    (eventually_lt_nhds he).filter_mono (hle.trans nhdsWithin_le_nhds)
  obtain ⟨t,ht,ht',ht'',htn⟩ := (h0.and (h1.and (he'.and (limit_approx hb U A ha he)))).exists
  exact hbad t ht ht' (hthin.nearby htn (by unfold ε at *; linarith only [ht'',hr]))

end Uniformity

end

/-! ### 46. A uniform proportional improvement -/

section
set_option maxHeartbeats 200000

/-- Uniform proportional improvement for all bounded inputs, with the
constant selected before the input. No numerical value of η is asserted. -/
noncomputable def UniformBound (E : Type*) [MetricSpace E] (n : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ S : Set E, Bornology.IsBounded S → 0 < diam S →
    ∃ c : E → Fin n, ∀ i, diam {x ∈ S | c x = i} < (1-η)*diam S

theorem uniformize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n)
    (h : ∀ {S : Set E}, Bornology.IsBounded S → 0 < diam S → PartitionBound n S) :
    UniformBound E n := by
  obtain ⟨q,hq,hq1,hthin⟩ := common_unit hn h (isCompact_closedBall (0:E) 1)
  refine ⟨(1-q)/2,by linarith,by linarith,?_⟩
  intro S hb hd
  rcases S.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · rw [diam_empty] at hd
    exact (lt_irrefl _ hd).elim
  let f : E → E := fun x => (diam S)⁻¹ • (x-p)
  have he : ∀ x y, dist (f x) (f y) = dist x y / diam S := by
    intro x y
    unfold f
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),dist_sub_right,
      div_eq_inv_mul]
  have hu : UnitSize (f '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he,div_le_one hd]
    exact dist_le_diam_of_mem hb hx hy
  have ha : f '' S ⊆ closedBall (0:E) 1 := by
    intro x hx
    exact mem_closedBall.mpr (hu x hx 0 ⟨p,hp,by simp [f]⟩)
  obtain ⟨c,hc⟩ := hthin (f '' S) ha hu
  refine ⟨c ∘ f,fun i => ?_⟩
  have hq' : q*diam S < (1-(1-q)/2)*diam S :=
    mul_lt_mul_of_pos_right (by linarith only [hq1]) hd
  apply lt_of_le_of_lt _ hq'
  apply diam_le_of_forall_dist_le (mul_nonneg hq.le hd.le)
  intro x hx y hy
  have hh := hc (f x) ⟨x,hx.1,rfl⟩ (f y) ⟨y,hy.1,rfl⟩ (hx.2.trans hy.2.symm)
  rwa [he,div_le_iff₀ hd] at hh

theorem uniform47 : UniformBound (EuclideanSpace ℝ (Fin 8)) 47 :=
  uniformize (by decide) borsuk8

theorem uniform4 : UniformBound (V 4) 7 := uniformize (by decide) borsuk4
theorem uniform5 : UniformBound (V 5) 11 := uniformize (by decide) borsuk5
theorem uniform6 : UniformBound (V 6) 19 := uniformize (by decide) borsuk6
theorem uniform7 : UniformBound (V 7) 35 := uniformize (by decide) borsuk7

end

/-! ### 47. Minimum balls and strict separation of the contact scale -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The contacts may be limit points, and need only belong to the closure.
The last two inequalities in the ball condition express containment and minimality. -/
noncomputable def HasContactPair (S : Set E) : Prop :=
  ∃ (c : E) (R : ℝ) (p q : E),
    (∀ x ∈ closure S, ‖x-c‖ ≤ R) ∧
    (∀ d : E, ∀ r : ℝ, (∀ x ∈ closure S, ‖x-d‖ ≤ r) → R ≤ r) ∧
    p ∈ closure S ∧ q ∈ closure S ∧ ‖p-c‖ = R ∧ ‖q-c‖ = R ∧ dist p q = diam S

/-- The minimum radius of a nontrivial compact set satisfies 2R² < D².
A positive contact weight supplies strictness. -/
theorem minimum_lt {K : Set E} (hk : IsCompact K) (hd : 0 < diam K)
    {R : ℝ} (hr : 0 ≤ R) (hmin : ∀ d : E, ∀ r : ℝ, (∀ x ∈ K, ‖x-d‖ ≤ r) → R ≤ r) :
    2*R^2 < diam K ^ 2 := by
  classical
  have hne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,diam_empty] at hd
    exact lt_irrefl _ hd
  obtain ⟨c,b,hb,hball,hcent⟩ := enclosing_contacts hk hne
  have hrad := hmin c (Real.sqrt b) (fun x hx => by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hball x hx))
  have hR := (sq_le_sq₀ hr (Real.sqrt_nonneg b)).mpr hrad
  rw [Real.sq_sqrt hb] at hR
  by_contra! hn
  have hb' : 0 < b := by linarith only [hR,hn,sq_pos_of_pos hd]
  obtain ⟨ι,fi,z,w,hz,_,hw,h₁,hs⟩ := eq_pos_convex_span_of_mem_convexHull hcent
  have hne' : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at h₁
    exact zero_ne_one h₁
  obtain ⟨i,hi⟩ := hne'
  have hv : ∑ j, w j • (z j-c) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h₁,hs,one_smul,sub_self]
  have hx := hz (mem_range_self i)
  have nn : ∀ j ∈ Finset.univ, 0 ≤ ⟪w j • (z j-c),z i-c⟫ := by
    intro j _
    have hy := hz (mem_range_self j)
    have he := (sq_le_sq₀ dist_nonneg hd.le).mpr (dist_le_diam_of_mem hk.isBounded hy.1 hx.1)
    rw [← dist_sub_right (z j) (z i) c,dist_eq_norm,norm_sub_sq_real,hy.2,hx.2] at he
    rw [real_inner_smul_left]
    exact mul_nonneg (hw j).le (by linarith only [he,hn,hR])
  have he := Finset.single_le_sum nn hi
  rw [← sum_inner,hv,inner_zero_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hx.2] at he
  exact (not_le_of_gt (mul_pos (hw i) hb')) he

end

/-! ### 48. Saving a cap with a diametrical pair of contacts -/

section
set_option maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem lift_contacts {n : ℕ} (hn : 0 < n)
    (finish : ∀ {K : Set E} {D : ℝ}, BallData K D →
      ∀ {p q}, p ∈ K → q ∈ K → ‖p‖ = 1 → ‖q‖ = 1 →
        dist p q = D → 2 < D^2 → Covered n D K)
    {S : Set E} (hb : Bornology.IsBounded S) (hd : 0 < diam S)
    (h : HasContactPair S) : PartitionBound n S := by
  obtain ⟨c,R,p,q,hball,hmin,hp,hq,hp1,hq1,hD⟩ := h
  have hk := hb.isCompact_closure
  have h2 : diam S ≤ 2*R := by
    rw [← hD]
    apply (dist_triangle_right p q c).trans
    rw [dist_eq_norm,dist_eq_norm,hp1,hq1,two_mul]
  have hr : 0 < R := by linarith only [hd,h2]
  have hm := minimum_lt hk (by rwa [diam_closure]) hr.le hmin
  rw [diam_closure] at hm
  let f : E → E := fun x => R⁻¹ • (x-c)
  have hf : Continuous f := by unfold f; fun_prop
  have he : ∀ x y, dist (f x) (f y) = dist x y / R := by
    intro x y
    unfold f
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_sub_right,
      div_eq_inv_mul]
  have he' : ∀ x, ‖f x‖ = ‖x-c‖ / R := by
    intro x
    unfold f
    rw [norm_smul_of_nonneg (inv_pos.mpr hr).le,div_eq_inv_mul]
  have ha : BallData (f '' closure S) (diam S/R) := by
    refine ⟨hk.image hf,?_,?_,div_pos hd hr,(div_le_iff₀ hr).mpr h2⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [he',div_le_one hr]
      exact hball _ hx
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [he]
      apply div_le_div_of_nonneg_right _ hr.le
      rw [← diam_closure]
      exact dist_le_diam_of_mem hk.isBounded hx hy
  have hc := finish ha (p := f p) (q := f q) ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    (by rw [he',hp1,div_self hr.ne']) (by rw [he',hq1,div_self hr.ne'])
    (by rw [he,hD]) (by rwa [div_pow,lt_div_iff₀ (sq_pos_of_pos hr)])
  apply Covered.partition _ subset_closure hd hn
  apply hc.pull hk f hf (mapsTo_image _ _)
  intro x _ y _ h
  rw [he] at h
  exact (div_lt_div_iff_of_pos_right hr).mp h

theorem contact46 {S : Set (EuclideanSpace ℝ (Fin 8))}
    (hb : Bornology.IsBounded S) (hd : 0 < diam S) (hc : HasContactPair S) :
    PartitionBound 46 S := by
  have h : PartitionBound (Fintype.card Six.Label + 2) S :=
    lift_contacts (by omega) (fromDiameterPair Six.fan (by rw [Six.count]; decide) Six.pieces)
      hb hd hc
  rwa [Six.count] at h

theorem contact_orthants {m : ℕ} {S : Set (V (m+2))} (hb : Bornology.IsBounded S)
    (hd : 0 < diam S) (hc : HasContactPair S) : PartitionBound (2^m + 2) S := by
  have h : m+1 ≤ Fintype.card (Signs m) := by rw [count_signs]; exact Nat.lt_two_pow_self
  rw [← count_signs]
  exact lift_contacts (by omega) (fromDiameterPair (orthants m) h
    (fun i => (fits_poly i).pieces)) hb hd hc

end

/-! ### 49. Monotonicity, the dimension cutoff and the axial formula -/

section
set_option maxHeartbeats 200000

/-- Strict monotonicity of sv - ru as the contact parameter increases
at fixed alpha, including the endpoint where u = 0. -/
theorem side_strict {u v b c : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hb : 0 ≤ b) (hbc : b < c) :
    Real.sqrt ((1+b)/2)*v - Real.sqrt ((1-b)/2)*u <
    Real.sqrt ((1+c)/2)*v - Real.sqrt ((1-c)/2)*u := by
  have h1 : Real.sqrt ((1+b)/2) < Real.sqrt ((1+c)/2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : Real.sqrt ((1-c)/2) ≤ Real.sqrt ((1-b)/2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith only [mul_lt_mul_of_pos_right h1 hv,mul_le_mul_of_nonneg_right h2 hu]

/-- The specific strict estimate used for d ≤ 8 has zero margin at this
formal d = 9 endpoint. This says nothing about failure of the conclusion. -/
theorem threshold_comparison :
    3*((1+1/8)/2:ℝ)-1-2*(1/3) = 1/48 ∧
    3*((1+1/9)/2:ℝ)-1-2*(1/3) = 0 := by norm_num

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

/-- Identify the exceptional point without an existential choice. -/
theorem Tight.axial_formula (F : Tight K D a r s) :
    Axial K a r ↔ join3 (r-Real.sqrt 3*s) 0 (0 : V m) ∈ K := by
  have hs : (Real.sqrt 3*s)^2 = 3*s^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  constructor
  · rintro ⟨p,hp,hl,h0⟩
    have he := slack_split p
    rw [hl.1,hl.2,h0,norm_zero,abs_zero] at he
    have hu : (r-Z p)^2 = (Real.sqrt 3*s)^2 := by
      linarith only [he,F.unit,F.eqn,hs]
    have hp' := sub_pos.mpr ((F.low_neg hp hl).trans F.rpos)
    have hpos := mul_pos (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 3)) F.spos
    have hz : Z p = r-Real.sqrt 3*s := by
      have h := congrArg Real.sqrt hu
      rw [Real.sqrt_sq hp'.le,Real.sqrt_sq hpos.le] at h
      linarith only [h]
    have hid := join_ZBH p
    rw [hz,hl.1,h0] at hid
    rwa [hid]
  · intro hp
    refine ⟨_,hp,⟨B_join _ _ _,?_⟩,H_join _ _ _⟩
    rw [slack,join_norm,Z_join,norm_zero]
    linarith only [F.unit,F.eqn,hs]

/-- In a low-high pair the clipped inequality becomes an identity. -/
theorem Frame.exact_cross (F : Frame K D a r s) {x y : V (m+2)}
    (hl : Low a r x) (hh : High r y) :
    (D^2 - dist x y ^ 2)/2 = ⟪H x,H y⟫ := by
  rw [F.dist_gap,hl.1,hl.2,hh.1,hh.2]
  ring

end

/-! ## VIII. Arbitrary closed spherical cells in Appendix A -/

/-! ### 50. One subspace for arbitrary closed cells -/

section
set_option maxHeartbeats 200000

/-! The extension below works also for nonpolyhedral covers. It does not
enter the proof of the concrete 47-part theorem. -/

theorem Fan.avoid_subspace {m : ℕ} {ι : Type*} [Finite ι] (C : Fan m ι)
    (W : Submodule ℝ (V m)) :
    ∃ R : V m ≃ₗᵢ[ℝ] V m, ∀ i, ∀ x ∈ W, ∀ y ∈ Wᗮ,
      x ∈ (C.rotate R).cell i → y ∈ (C.rotate R).cell i → x ≠ 0 → y ≠ 0 → False := by
  let F := fun i => ({ U := {x ∈ C.cell i | ‖x‖ = 1}
                       V := {x ∈ C.cell i | ‖x‖ = 1}
                       W := W
                       cu := (C.closed i).inter (isClosed_eq continuous_norm continuous_const)
                       cv := (C.closed i).inter (isClosed_eq continuous_norm continuous_const)
                       nu := fun _ hx => hx.2
                       nv := fun _ hy => hy.2
                       cross := fun x hx y hy => C.acute i x hx.1 y hy.1 } : Barrier (V m))
  obtain ⟨R,hR⟩ := avoid_all (range F) (finite_range _)
  refine ⟨R.symm,?_⟩
  intro i x hx y hy cx cy nx ny
  have hgood := hR (F i) (mem_range_self _)
  have dx : R (direction x) ∈ C.cell i := by
    have h := (C.rotate R.symm).direction_mem cx
    change R.symm.symm (direction x) ∈ C.cell i at h
    simpa using h
  have dy : R (direction y) ∈ C.cell i := by
    have h := (C.rotate R.symm).direction_mem cy
    change R.symm.symm (direction y) ∈ C.cell i at h
    simpa using h
  refine hgood (direction x) (W.smul_mem _ hx) ⟨dx,?_⟩ (direction y)
    (Wᗮ.smul_mem _ hy) ⟨dy,?_⟩
  · rw [R.norm_map,direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]
  · rw [R.norm_map,direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ny)]

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

noncomputable def Exposes (K : Set (V (m+2))) (a r : ℝ) (C : Fan m ι) (v : V m) : Prop :=
  ∀ i, ∀ x ∈ K, ∀ y ∈ K, Low a r x → High r y → H x ∈ C.cell i → H y ∈ C.cell i →
    H x ≠ 0 → H y ≠ 0 → 0 < ⟪v,H y⟫

/-- For arbitrary cells only one fixed subspace, the span of the low
vectors, is used. The rotation now acts in the reverse direction. -/
theorem Tight.expose [Finite ι] (F : Tight K D a r s) (C : Fan m ι) :
    ∃ (R : V m ≃ₗᵢ[ℝ] V m) (v : V m), Exposes K a r (C.rotate R) v := by
  let X := H '' {x ∈ K | Low a r x}
  obtain ⟨R,hR⟩ := C.avoid_subspace (Submodule.span ℝ X)
  obtain ⟨v,_,hv⟩ := basis_sum X
  refine ⟨R,v,?_⟩
  intro i x hx y hy hl hh cx cy nx ny
  have hx' : H x ∈ Submodule.span ℝ X := Submodule.subset_span ⟨x,⟨hx,hl⟩,rfl⟩
  have nn : ∀ z ∈ X, 0 ≤ ⟪z,H y⟫ := by
    rintro _ ⟨p,⟨hp,hpl⟩,rfl⟩
    exact F.low_high hp hy hpl hh
  obtain ⟨hn,hz⟩ := hv (H y) nn
  exact hn.lt_of_ne fun e => hR i _ hx' _ (hz e.symm) cx cy nx ny

end

/-! ### 51. Shearing the lower half -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

/-- Shear only the lower half. The two halves meet without displacement
on the seam Z = 0. -/
noncomputable def shear (v : V m) (d : ℝ) (x : V (m+2)) := H x + (d*Z x) • v

@[simp] theorem shear_zero (v : V m) (x : V (m+2)) : shear v 0 x = H x := by
  simp [shear]

@[fun_prop] theorem shear_cont (v : V m) (d : ℝ) : Continuous (shear v d) := by
  unfold shear
  fun_prop

theorem shear_joint (v : V m) :
    Continuous (fun p : ℝ × V (m+2) => shear v p.1 p.2) := by
  unfold shear
  fun_prop

namespace Tight
variable (F : Tight K D a r s)
include F

theorem high_sides (hx : x ∈ K) (hy : y ∈ K) (hz : 0 ≤ Z x) (hw : r ≤ Z y)
    (ht : |B y| < s) (cx : H x ∈ C.cell i) (cy : H y ∈ C.cell i) :
    dist x y < D := by
  by_contra! h
  have he := F.nonpos cx cy h
  have hm := (gap_master (F.from_contact hx)).trans he
  have hn := mul_nonneg hz (sub_nonneg.mpr hw)
  have hb : |B x| = 0 := by
    by_contra hne
    have hp := mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
    linarith only [hm,hn,F.nonneg hy,hp]
  unfold sep gap at he
  rw [hb,zero_mul] at he
  linarith only [he,F.apos,F.nonneg hx,F.nonneg hy,mul_nonneg hz (F.rpos.le.trans hw)]

theorem high_safe (hx : x ∈ K) (hy : y ∈ K) (hz : 0 ≤ Z x) (hw : 0 ≤ Z y)
    (tx : |B x| < s) (ty : |B y| < s) (cx : H x ∈ C.cell i) (cy : H y ∈ C.cell i) :
    dist x y < D := by
  rcases lt_or_ge (Z y) r with hw'|hw'
  · rcases lt_or_ge (Z x) r with hz'|hz'
    · exact F.below hx hy hz' hw' cx cy
    rw [dist_comm]
    exact F.high_sides hy hx hw hz' tx cy cx
  exact F.high_sides hx hy hz hw' ty cx cy

theorem low_safe (C : Fan m ι) (v : V m) (i : ι) :
    ∀ᶠ d in 𝓝 (0:ℝ), Safe D {x ∈ K | Z x ≤ 0 ∧ shear v d x ∈ C.cell i} := by
  let P := fun d x => Z x ≤ 0 ∧ shear v d x ∈ C.cell i
  have hc : IsClosed {p : ℝ × V (m+2) | P p.1 p.2} :=
    (isClosed_le (continuous_Z.comp continuous_snd) continuous_const).inter
      ((C.closed i).preimage (shear_joint v))
  apply persist_safe (P := P) F.compact hc
  intro x hx y hy
  have cx : H x ∈ C.cell i := by simpa only [shear_zero] using hx.2.2
  have cy : H y ∈ C.cell i := by simpa only [shear_zero] using hy.2.2
  exact F.below hx.1 hy.1 (hx.2.1.trans_lt F.rpos) (hy.2.1.trans_lt F.rpos) cx cy

/-- Necessary inequalities for a hypothetical bad mixed pair. -/
theorem mixed {d : ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (hz : Z x ≤ 0) (hw : 0 ≤ Z y) (tx : |B x| < s) (ty : |B y| < s)
    (cx : shear v d x ∈ C.cell i) (cy : H y ∈ C.cell i) (h : D ≤ dist x y) :
    Z x < 0 ∧ sep a x y + d*(-Z x)*⟪v,H y⟫ ≤ 0 := by
  have hn := C.acute i _ cx _ cy
  rw [shear,inner_add_left,real_inner_smul_left] at hn
  constructor
  · apply hz.lt_of_ne
    intro he
    rw [shear,he,mul_zero,zero_smul,add_zero] at cx
    exact (not_le_of_gt (F.high_safe hx hy he.ge hw tx ty cx cy)) h
  · have hh := (sq_le_sq₀ F.pos.le dist_nonneg).mpr h
    linarith only [F.lower x y,hn,hh]

end Tight

end

/-! ### 52. Gluing the two halves with a common set of labels -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

noncomputable def RemovedSafe (A : Set (V (m+2))) (C : Fan m ι) (i : ι) (l D : ℝ) :=
  ∀ x ∈ A, Z x ≤ 0 → ‖H x‖ ≤ l → ∀ y ∈ A, Z y ≤ 0 ∨ H y ∈ C.cell i → dist x y < D

noncomputable def MixedSafe (A : Set (V (m+2))) (C : Fan m ι) (i : ι) (v : V m) (d l D : ℝ) :=
  ∀ x ∈ A, Z x ≤ 0 → l ≤ ‖H x‖ → shear v d x ∈ C.cell i →
    ∀ y ∈ A, 0 ≤ Z y → H y ∈ C.cell i → dist x y < D

theorem Safe.join {E : Type*} [MetricSpace E] {D : ℝ} {A B : Set E}
    (ha : Safe D A) (hb : Safe D B) (hc : ∀ x ∈ A, ∀ y ∈ B, dist x y < D) :
    Safe D (A ∪ B) := by
  intro x hx y hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact ha _ hx _ hy
  · exact hc _ hx _ hy
  · rw [dist_comm]; exact hc _ hy _ hx
  · exact hb _ hx _ hy

/-- Both halves and the possible extra band share the same labels.
The auxiliary threshold can be negative when no band is needed. -/
theorem Tight.slices [Fintype ι] (F : Tight K D a r s)
    {t d l : ℝ} (hk : ‖k‖ ≤ 1) (ht : 0 < t) (hts : 2*r*t < s)
    (hband : RemovedSafe (remain K r k t) C i l D)
    (hlo : ∀ j, Safe D {x ∈ K | Z x ≤ 0 ∧ shear v d x ∈ C.cell j})
    (hmix : ∀ j, MixedSafe (remain K r k t) C j v d l D) :
    Covered (Fintype.card ι + 2) D K := by
  classical
  refine Covered.attach (tilt k t) (Subset.refl K) (F.tilt_caps hk ht) ?_
  let A := remain K r k t
  let L := fun j => {x ∈ A | Z x ≤ 0 ∧ l ≤ ‖H x‖ ∧ shear v d x ∈ C.cell j}
  let U := fun j => {x ∈ A | 0 ≤ Z x ∧ H x ∈ C.cell j}
  let B := fun j => {x ∈ A | j = i ∧ Z x ≤ 0 ∧ ‖H x‖ ≤ l}
  have ha : IsCompact A := F.compact_remain k t
  have hb : ∀ j, IsCompact (B j) := by
    intro j
    by_cases he : j = i
    · simp only [B,he,true_and]
      exact ha.inter_right ((isClosed_le continuous_Z continuous_const).inter
        (isClosed_le continuous_H.norm continuous_const))
    · simp [B,he]
  refine Covered.build le_rfl (fun j => B j ∪ (L j ∪ U j)) ?_ ?_
  · intro j
    have hl : IsCompact (L j) :=
      ha.inter_right ((isClosed_le continuous_Z continuous_const).inter
        ((isClosed_le continuous_const continuous_H.norm).inter
          ((C.closed j).preimage (shear_cont v d))))
    have hu : IsCompact (U j) :=
      ha.inter_right ((isClosed_le continuous_const continuous_Z).inter
        ((C.closed j).preimage continuous_H))
    have hL : Safe D (L j) := fun x hx y hy =>
      hlo j _ ⟨hx.1.1,hx.2.1,hx.2.2.2⟩ _ ⟨hy.1.1,hy.2.1,hy.2.2.2⟩
    have hU : Safe D (U j) := fun x hx y hy => F.high_safe hx.1.1 hy.1.1 hx.2.1 hy.2.1
      (F.inside ht hts hx.1) (F.inside ht hts hy.1) (C := C) (i := j) hx.2.2 hy.2.2
    have hB : Safe D (B j) := fun x hx y hy =>
      hband _ hx.1 hx.2.2.1 hx.2.2.2 _ hy.1 (Or.inl hy.2.2.1)
    refine ⟨(hb j).union (hl.union hu),hB.join (hL.join hU ?_) ?_⟩
    · exact fun x hx y hy => hmix j _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 _ hy.1 hy.2.1 hy.2.2
    · intro x hx y hy
      have hc := hband _ hx.1 hx.2.2.1 hx.2.2.2
      rcases hy with hy|hy
      · exact hc _ hy.1 (Or.inl hy.2.1)
      · exact hc _ hy.1 (Or.inr (hx.2.1 ▸ hy.2.2))
  · intro x hx
    rcases le_total (Z x) 0 with h|h
    · rcases le_total ‖H x‖ l with hl|hl
      · exact ⟨i,Or.inl ⟨hx,rfl,h,hl⟩⟩
      obtain ⟨j,hj⟩ := C.covers (shear v d x)
      exact ⟨j,Or.inr (Or.inl ⟨hx,h,hl,hj⟩)⟩
    obtain ⟨j,hj⟩ := C.covers (H x)
    exact ⟨j,Or.inr (Or.inr ⟨hx,h,hj⟩)⟩

end

/-! ### 53. Mixed pairs and the limiting gap -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

noncomputable def testPairs (A : Set (V (m+2))) (C : Fan m ι) (i : ι) (D : ℝ) :=
  {p ∈ A ×ˢ A | Z p.1 ≤ 0 ∧ 0 ≤ Z p.2 ∧ H p.2 ∈ C.cell i ∧ D ≤ dist p.1 p.2}

theorem compact_test {A : Set (V (m+2))} (h : IsCompact A) (C : Fan m ι) (i : ι) (D : ℝ) :
    IsCompact (testPairs A C i D) :=
  (h.prod h).inter_right
    ((isClosed_le (continuous_Z.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const (continuous_Z.comp continuous_snd)).inter
        (((C.closed i).preimage (continuous_H.comp continuous_snd)).inter
          (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))))

namespace Tight
variable (F : Tight K D a r s)
include F

theorem witness (hex : Exposes K a r C v) (hx : x ∈ K) (hy : y ∈ K)
    (hz : Z x ≤ 0) (hw : Z y ≤ r) (ty : |B y| < s)
    (cx : H x ∈ C.cell i) (cy : H y ∈ C.cell i)
    (h : D ≤ dist x y) (hv : ⟪v,H y⟫ ≤ 0) : Low a r x ∧ H x = 0 := by
  have e : Z y = r := hw.eq_or_lt.resolve_right fun h' =>
    (not_le_of_gt (F.below hx hy (hz.trans_lt F.rpos) h' cx cy)) h
  obtain ⟨ht,hd,he⟩ := tight_end (F.from_contact hx) (abs_nonneg _) ty
    (F.nonneg hy) e (F.nonpos cx cy h)
  have hl : Low a r x := ⟨abs_eq_zero.mp ht,hd⟩
  have hh : High r y := ⟨e,he⟩
  exact ⟨hl,by
    by_contra hn
    exact (not_le_of_gt (hex i x hx y hy hl hh cx cy hn (F.high_ne hh ty))) hv⟩

theorem lower_plane (hx : x ∈ K) (hy : y ∈ K) :
    Z x*(Z y-r) ≤ sep a x y := by
  have h := gap_master (w := Z y) (b := |B y|) (e := slack y) (F.from_contact hx)
  have hh := mul_nonneg (sub_nonneg.mpr (F.side_le hy)) (abs_nonneg (B x))
  unfold sep
  linarith only [h,hh,F.nonneg hy]

theorem axial_gap {p} (hp : p ∈ K) (hl : Low a r p) (h0 : H p = 0)
    (hx : x ∈ K) (hy : y ∈ K) (hw : r ≤ Z y) :
    0 ≤ sep a x y ∧ (sep a x y ≤ 0 →
      slack y + Z p*(Z y-r) = 0 ∧ (r < Z y → H x = 0)) := by
  have hm := gap_master (w := Z y) (b := |B y|) (e := slack y) (F.from_contact hx)
  have hn := mul_nonneg (sub_nonneg.mpr (F.side_le hy)) (abs_nonneg (B x))
  obtain ⟨h1,h2⟩ := F.bottom hx hp hl h0
  have hh := F.extra hp hl h0 hy
  have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hw)
  unfold sep
  refine ⟨by linarith only [hm,hn,hh,h3],fun h => ⟨by linarith only [hm,hn,hh,h3,h],?_⟩⟩
  intro hw'
  apply h2
  by_contra he
  have h4 := mul_pos (sub_pos.mpr (h1.lt_of_ne he)) (sub_pos.mpr hw')
  linarith only [h4,hm,hn,hh,h]

end Tight

end

/-! ### 54. The mixed estimate when the axial point is absent -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

/-- The two different powers of ε keep the displacement smaller than the
tilt and larger than its quadratic height error. -/
theorem shear_estimate {z w b g l e r : ℝ} (hz : z < 0) (he : 0 < e)
    (hb : 0 ≤ b) (cut : w + e^2*b ≤ wall r (e^2))
    (lower : z*(w-r) ≤ g) (upper : g + e^3*(-z)*l ≤ 0) :
    w ≤ wall r (e^2) ∧ b+e*l ≤ 2*r*e^2 ∧ l ≤ 2*r*e := by
  have hw := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg e) hb)).trans cut
  have h1 : b+e*l ≤ 2*r*e^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (neg_pos.mpr hz) (sq_pos_of_pos he))
    unfold wall at cut
    linarith only [mul_le_mul_of_nonneg_left cut (neg_nonneg.mpr hz.le),lower,upper]
  exact ⟨hw,h1,le_of_mul_le_mul_left (by linarith only [hb,h1]) he⟩

namespace Tight
variable (F : Tight K D a r s)
include F

theorem free_absent_one (hex : Exposes K a r C v) (ha : ¬ Axial K a r) (i : ι) :
    ∀ᶠ e in 𝓝 (0:ℝ), 0 < e → 2*r*e^2 < s →
      MixedSafe (remain K r 0 (e^2)) C i v (e^3) (-1) D := by
  let P := fun (e : ℝ) (p : V (m+2) × V (m+2)) =>
    shear v (e^3) p.1 ∈ C.cell i ∧ Z p.2 ≤ wall r (e^2) ∧
    |B p.2|+e*⟪v,H p.2⟫ ≤ 2*r*e^2 ∧ ⟪v,H p.2⟫ ≤ 2*r*e
  have cl : IsClosed {q : ℝ × V (m+2) × V (m+2) | P q.1 q.2} := by
    have hc : Continuous (fun q : ℝ × V (m+2) × V (m+2) => shear v (q.1^3) q.2.1) := by
      unfold shear
      fun_prop
    have hw : Continuous (fun q : ℝ × V (m+2) × V (m+2) => wall r (q.1^2)) := by
      unfold wall
      fun_prop
    have hi : Continuous (fun q : ℝ × V (m+2) × V (m+2) => ⟪v,H q.2.2⟫) := by fun_prop
    exact ((C.closed i).preimage hc).inter
      ((isClosed_le (continuous_Z.comp continuous_snd.snd) hw).inter
      ((isClosed_le ((continuous_B.comp continuous_snd.snd).abs.add
        (continuous_fst.mul hi)) (continuous_const.mul (continuous_fst.pow 2))).inter
      (isClosed_le hi (continuous_const.mul continuous_fst))))
  have h0 : ∀ p ∈ testPairs K C i D, ¬ P 0 p := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hz,_,cy,hd⟩ ⟨cx,hw,hb,hv⟩
    have hv' : ⟪v,H y⟫ ≤ 0 := by simpa using hv
    have ty : |B y| < s := lt_of_le_of_lt (by simpa using hb) F.spos
    have hw' : Z y ≤ r := by simpa [wall] using hw
    have cx' : H x ∈ C.cell i := by simpa using cx
    obtain ⟨hl,hz'⟩ := F.witness hex hx hy hz hw' ty cx' cy hd hv'
    exact ha ⟨x,hx,hl,hz'⟩
  filter_upwards [persist_closed (P := P) (compact_test F.compact C i D) cl h0] with e he
  intro ep es x hx hz _ cx y hy hw cy
  by_contra! h
  have ht := sq_pos_of_pos ep
  obtain ⟨hn,hm⟩ := F.mixed hx.1 hy.1 hz hw (F.inside ht es hx)
    (F.inside ht es hy) cx cy h
  have hcut : Z y + e^2*|B y| ≤ wall r (e^2) := by
    simpa only [tilt,inner_zero_left,add_zero] using hy.2
  exact he (x,y) ⟨⟨hx.1,hy.1⟩,hz,hw,cy,h⟩ ⟨cx,
    shear_estimate hn ep (abs_nonneg _) hcut (F.lower_plane hx.1 hy.1) hm⟩

end Tight

end

/-! ### 55. The band argument when the axial point is present -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

namespace Tight
variable (F : Tight K D a r s)
include F

/-- Assign a low band near the zero fiber to a single label. Its safety
against the entire lower half is independent of the future shear. -/
theorem band {p} (hp : p ∈ K) (hl : Low a r p) (h0 : H p = 0)
    {t : ℝ}
    (hc : ∀ y ∈ remain K r k t, H y ∈ C.cell i → r ≤ Z y →
      slack y + Z p*(Z y-r) ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ RemovedSafe (remain K r k t) C i l D := by
  let A := remain K r k t
  let B := {q ∈ A ×ˢ A | Z q.1 ≤ 0 ∧ (Z q.2 ≤ 0 ∨ H q.2 ∈ C.cell i) ∧ D ≤ dist q.1 q.2}
  have hA : IsCompact A := F.compact_remain k t
  have htest : IsClosed {q : V (m+2) × V (m+2) |
      Z q.1 ≤ 0 ∧ (Z q.2 ≤ 0 ∨ H q.2 ∈ C.cell i) ∧ D ≤ dist q.1 q.2} :=
    ((isClosed_le (continuous_Z.comp continuous_fst) continuous_const).inter
      (((isClosed_le (continuous_Z.comp continuous_snd) continuous_const).union
        ((C.closed i).preimage (continuous_H.comp continuous_snd))).inter
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))))
  have hB : IsCompact B := (hA.prod hA).inter_right htest
  have hz : ∀ q ∈ B, ¬ ‖H q.1‖ ≤ 0 := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hz,hc',hd⟩ he
    have hx0 : H x = 0 := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
    have hxy : 0 ≤ ⟪H x,H y⟫ := by rw [hx0,inner_zero_left]
    have hn : sep a x y ≤ 0 := by
      have hh := (sq_le_sq₀ F.pos.le dist_nonneg).mpr hd
      linarith only [F.lower x y,hh,hxy]
    rcases lt_or_ge (Z y) r with h|h
    · have hu : 0 < sep a x y :=
        tight_below F.apos F.rpos F.spos F.eqn (F.from_contact hx.1) (F.from_contact hy.1)
          (abs_nonneg _) (abs_nonneg _) (F.side_le hx.1) (F.side_le hy.1)
          (F.nonneg hx.1) (F.nonneg hy.1) (hz.trans_lt F.rpos) h
      exact (not_le_of_gt hu) hn
    have cy : H y ∈ C.cell i := hc'.resolve_left (not_le_of_gt (F.rpos.trans_le h))
    exact hc y hy cy h ((F.axial_gap hp hl h0 hx.1 hy.1 h).2 hn).1
  let Q := fun (l : ℝ) (q : V (m+2) × V (m+2)) => ‖H q.1‖ ≤ l
  have hcl : IsClosed {p : ℝ × V (m+2) × V (m+2) | Q p.1 p.2} :=
    isClosed_le (continuous_H.comp continuous_snd.fst).norm continuous_fst
  have hp' := persist_closed (P := Q) hB hcl hz
  obtain ⟨l,hl',ht⟩ := small_pos hp'
  refine ⟨l,hl',?_⟩
  intro x hx h1 h2 y hy h3
  exact lt_of_not_ge fun h4 => ht (x,y) ⟨⟨hx,hy⟩,h1,h3,h4⟩ h2

theorem free_present_one (hex : Exposes K a r C v)
    {p} (hp : p ∈ K) (hl : Low a r p) (h0 : H p = 0)
    {t l : ℝ} (ht : 0 < t) (ts : 2*r*t < s) (hl' : 0 < l) (k : V m) (i : ι) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → MixedSafe (remain K r k t) C i v d l D := by
  let A := remain K r k t
  let P := fun (d : ℝ) (q : V (m+2) × V (m+2)) =>
    shear v d q.1 ∈ C.cell i ∧ l ≤ ‖H q.1‖ ∧ ⟪v,H q.2⟫ ≤ 0
  have hdot : Continuous (fun q : ℝ × V (m+2) × V (m+2) => ⟪v,H q.2.2⟫) := by fun_prop
  have hc : IsClosed {q : ℝ × V (m+2) × V (m+2) | P q.1 q.2} :=
    ((C.closed i).preimage ((shear_joint v).comp
      (continuous_fst.prodMk continuous_snd.fst))).inter
      ((isClosed_le continuous_const (continuous_H.comp continuous_snd.fst).norm).inter
        (isClosed_le hdot continuous_const))
  have hn : ∀ q ∈ testPairs A C i D, ¬ P 0 q := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hz,_,cy,hd⟩ ⟨cx,hx',hv⟩
    have nx : H x ≠ 0 := norm_pos_iff.mp (hl'.trans_le hx')
    have cx' : H x ∈ C.cell i := by simpa only [shear_zero] using cx
    rcases le_or_gt (Z y) r with hw|hw
    · exact nx (F.witness hex hx.1 hy.1 hz hw (F.inside ht ts hy) cx' cy hd hv).2
    have h := F.nonpos cx' cy hd
    exact nx (((F.axial_gap hp hl h0 hx.1 hy.1 hw.le).2 h).2 hw)
  have he := persist_closed (P := P) (compact_test (F.compact_remain k t) C i D) hc hn
  filter_upwards [he] with d hd
  intro dp x hx hz hx' cx y hy hw cy
  by_contra! h
  obtain ⟨hz',hm⟩ := F.mixed hx.1 hy.1 hz hw (F.inside ht ts hx) (F.inside ht ts hy) cx cy h
  have hg : 0 ≤ sep a x y := by
    rcases le_total (Z y) r with h'|h'
    · exact (mul_nonneg_of_nonpos_of_nonpos hz (sub_nonpos.mpr h')).trans
        (F.lower_plane hx.1 hy.1)
    exact (F.axial_gap hp hl h0 hx.1 hy.1 h').1
  have hv : ⟪v,H y⟫ ≤ 0 := le_of_mul_le_mul_left
    (by rw [mul_zero]; linarith only [hg,hm]) (mul_pos dp (neg_pos.mpr hz'))
  exact hd (x,y) ⟨⟨hx,hy⟩,hz,hw,cy,h⟩ ⟨cx,hx',hv⟩

end Tight

end

/-! ### 56. The two-cap bound without finite generation -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}
variable {ι : Type*} {C : Fan m ι} {i : ι} {v k : V m} {x y : V (m+2)}

namespace Tight
variable [Fintype ι] (F : Tight K D a r s)
include F

theorem free_absent (hex : Exposes K a r C v) (ha : ¬ Axial K a r) :
    Covered (Fintype.card ι+2) D K := by
  have h1 : Tendsto (fun e : ℝ => e^2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2 : Continuous (fun e : ℝ => e^2)).tendsto 0
  have h2 : Tendsto (fun e : ℝ => e^3) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 3 : Continuous (fun e : ℝ => e^3)).tendsto 0
  have h3 := h1.eventually (small_tilt F.spos r)
  have h4 := h2.eventually (eventually_all.mpr (F.low_safe C v))
  have h5 := eventually_all.mpr (F.free_absent_one hex ha)
  obtain ⟨e,he,ht,hl,hm⟩ := small_pos (h3.and (h4.and h5))
  obtain ⟨i,_⟩ := C.covers 0
  apply F.slices (C := C) (v := v) (i := i) (d := e^3) (l := -1)
    (k := 0) (by simp) (sq_pos_of_pos he) ht _ hl (fun j => hm j he ht)
  intro x _ _ h
  exact (not_le_of_gt (show -1 < ‖H x‖ by linarith only [norm_nonneg (H x)]) h).elim

theorem free_present (hex : Exposes K a r C v) (ha : Axial K a r) :
    Covered (Fintype.card ι+2) D K := by
  obtain ⟨p,hp,hl,h0⟩ := ha
  obtain ⟨i,_,k,hk,ha'⟩ := C.first_axis
  obtain ⟨t,ht,ts,hc⟩ := small_pos ((small_tilt F.spos r).and
    (F.tilt_clear p (C := C) (i := i) ha'))
  obtain ⟨l,hl',hs⟩ := F.band (C := C) (i := i) hp hl h0 (hc ht)
  obtain ⟨d,hd,hlo,hmi⟩ := small_pos ((eventually_all.mpr (F.low_safe C v)).and
    (eventually_all.mpr (F.free_present_one hex hp hl h0 ht ts hl' k)))
  exact F.slices hk ht ts hs hlo (fun j => hmi j hd)

/-- Arbitrary closed nonobtuse covers. No finite generation hypothesis. -/
theorem any_cover (C : Fan m ι) : Covered (Fintype.card ι+2) D K := by
  obtain ⟨R,v,hex⟩ := F.expose C
  by_cases h : Axial K a r
  · exact F.free_present hex h
  · exact F.free_absent hex h

end Tight

end

/-! ### 57. Coning a closed spherical cover -/

section
set_option maxHeartbeats 200000

/-- A closed cover of the unit sphere, specified by its actual sets.
No polyhedral or convexity hypothesis. -/
structure SphereCover (m : ℕ) (ι : Type*) where
  patch : ι → Set (V m)
  closed : ∀ i, IsClosed (patch i)
  unit : ∀ i, ∀ x ∈ patch i, ‖x‖ = 1
  covers : ∀ x, ‖x‖ = 1 → ∃ i, x ∈ patch i
  nonnegative : ∀ i, ∀ x ∈ patch i, ∀ y ∈ patch i, 0 ≤ ⟪x,y⟫

namespace SphereCover
variable {m : ℕ} {ι : Type*} (C : SphereCover m ι)

noncomputable def cone (i : ι) := {x | x = (0 : V m) ∨ direction x ∈ C.patch i}

theorem cone_closed (i : ι) : IsClosed (C.cone i) := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  have hc : ContinuousAt (direction (m := m)) x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  right
  by_contra hn
  have he : ∀ᶠ y in 𝓝 x, direction y ∉ C.patch i :=
    hc.tendsto ((C.closed i).isOpen_compl.mem_nhds hn)
  obtain ⟨y,hy,hy',he'⟩ := (hx.and_eventually ((eventually_ne_nhds h).and he)).exists
  exact he' (hy.resolve_left hy')

theorem cone_scale (i : ι) (x : V m) (hx : x ∈ C.cone i) (t : ℝ) (ht : 0 ≤ t) :
    t • x ∈ C.cone i := by
  rcases ht.eq_or_lt with rfl|ht'
  · exact Or.inl (zero_smul _ _)
  rcases hx with rfl|hx
  · exact Or.inl (smul_zero _)
  right
  have he : direction (t • x) = direction x := by
    rw [direction,direction,norm_smul_of_nonneg ht,mul_inv_rev,mul_smul,
      inv_smul_smul₀ ht'.ne']
  rwa [he]

theorem cone_nonnegative (i : ι) (x : V m) (hx : x ∈ C.cone i)
    (y : V m) (hy : y ∈ C.cone i) : 0 ≤ ⟪x,y⟫ := by
  by_cases ex : x = 0
  · rw [ex,inner_zero_left]
  by_cases ey : y = 0
  · rw [ey,inner_zero_right]
  have h := C.nonnegative i _ (hx.resolve_left ex) _ (hy.resolve_left ey)
  unfold direction at h
  rw [real_inner_smul_left,real_inner_smul_right] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (inv_pos.mpr
    (norm_pos_iff.mpr ex))) (inv_pos.mpr (norm_pos_iff.mpr ey))

noncomputable def coned [Nonempty ι] : Fan m ι where
  cell := C.cone
  closed := C.cone_closed
  covers x := by
    by_cases hx : x = 0
    · exact ⟨Classical.arbitrary ι,Or.inl hx⟩
    have hn := norm_pos_iff.mpr hx
    have he : ‖direction x‖ = 1 := by
      rw [direction,norm_smul_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
    obtain ⟨i,hi⟩ := C.covers _ he
    exact ⟨i,Or.inr hi⟩
  scale := C.cone_scale
  acute := C.cone_nonnegative

end SphereCover

end

/-! ### 58. The bounds for arbitrary closed cells -/

section
set_option maxHeartbeats 200000

variable {m : ℕ} {K : Set (V (m+2))} {D a r s : ℝ}

variable {ι : Type*} [Fintype ι]

/-- The general result for any finite closed nonobtuse spherical cover.
For 4 ≤ d ≤ 8 use m = d - 2 and Nₘ = card ι. -/
theorem SphereCover.partition (C : SphereCover m ι) (hd : m+2 ≤ 8)
    (hc : m+1 ≤ Fintype.card ι) {S : Set (V (m+2))}
    (hb : Bornology.IsBounded S) (hdiam : 0 < diam S) :
    PartitionBound (Fintype.card ι + 3) S := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply reduce_to_ball (by omega) _ hb hdiam
  intro K D h p hKp q hKq hp1 hq1 hw
  rcases h.two.eq_or_lt with h2|h2
  · exact (antipodes h h2).mono (by omega) Subset.rfl
  have hlo := wide_eighth hd hw
  obtain ⟨R,a,r,s,F,he,hba⟩ := h.orient h2 hKp hKq hp1 hq1 (by linarith only [hlo])
  apply h.back R
  rcases hba.eq_or_lt with ha|ha
  · have Ht : Tight (R '' K) D a r s := ⟨F,by linarith only [ha]⟩
    exact (Ht.any_cover C.coned).mono (by omega) Subset.rfl
  · exact F.shorter C.coned (hlo.trans_eq he.symm) ha

theorem SphereCover.uniform (C : SphereCover m ι) (hd : m+2 ≤ 8)
    (hc : m+1 ≤ Fintype.card ι) :
    UniformBound (V (m+2)) (Fintype.card ι+3) :=
  uniformize (by omega) (C.partition hd hc)

/-- A diameter pair on the minimum enclosing sphere. This implication
places no upper bound on m. -/
theorem SphereCover.contacts (C : SphereCover m ι) (hc : m+1 ≤ Fintype.card ι)
    {S : Set (V (m+2))} (hb : Bornology.IsBounded S) (hdiam : 0 < diam S)
    (hpq : HasContactPair S) : PartitionBound (Fintype.card ι + 2) S := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply lift_contacts (by omega) _ hb hdiam hpq
  intro K D h p q hp hq hp1 hq1 hd hg
  rcases h.two.eq_or_lt with h2|h2
  · exact (antipodes h h2).mono (by omega) Subset.rfl
  have hd' := congrArg (fun z : ℝ => z^2) hd
  simp only [dist_eq_norm,norm_sub_sq_real,hp1,hq1] at hd'
  obtain ⟨R,a,r,s,F,he,_⟩ := h.orient h2 hp hq hp1 hq1 (by linarith only [hd',hg])
  have ht : Tight (R '' K) D a r s := ⟨F,by linarith only [he,hd',F.diam_sq]⟩
  exact h.back R (ht.any_cover C.coned)

end

/-! ## IX. Both minima and the numerical theorems -/

/-! ### 59. An automatic lower bound on the number of labels -/

section
set_option maxHeartbeats 400000

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- The m+1 test vectors have strictly negative products in distinct
positions. They therefore need different labels even on boundaries. -/
theorem Fan.min_labels (C : Fan m ι) : m+1 ≤ Fintype.card ι := by
  let o : V m := (WithLp.equiv 2 (Fin m → ℝ)).symm (fun _ => (1 : ℝ))
  let v : Option (Fin m) → V m := fun i =>
    Option.elim i (-o) (fun j => EuclideanSpace.single j ((m:ℝ)+1) - o)
  have ho : ⟪o,o⟫ = (m:ℝ) := by simp [o, PiLp.inner_apply]
  have hn : ∀ i j, i ≠ j → ⟪v i,v j⟫ < 0 := by
    rintro (_|i) (_|j) hij
    · exact (hij rfl).elim
    · change ⟪-o,EuclideanSpace.single j ((m:ℝ)+1) - o⟫ < 0
      rw [inner_neg_left,inner_sub_right,ho,EuclideanSpace.inner_single_right]
      simp [o]
    · change ⟪EuclideanSpace.single i ((m:ℝ)+1) - o,-o⟫ < 0
      rw [inner_neg_right,inner_sub_left,ho,EuclideanSpace.inner_single_left]
      simp [o]
    · have h : i ≠ j := fun he => hij (congrArg some he)
      change ⟪EuclideanSpace.single i ((m:ℝ)+1) - o,
        EuclideanSpace.single j ((m:ℝ)+1) - o⟫ < 0
      rw [inner_sub_right,inner_sub_left,inner_sub_left,ho,
        EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right,EuclideanSpace.single_apply,
        if_neg h]
      simp [o]
      linarith [(Nat.cast_nonneg (α := ℝ) m)]
  choose f hf using fun i => C.covers (v i)
  have h : Function.Injective f := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    exact by_contra fun h => (not_lt.mpr (C.acute _ _ hi _ (hf j))) (hn i j h)
  simpa using Fintype.card_le_of_injective f h

theorem SphereCover.min_labels (C : SphereCover m ι) (hm : 0 < m) :
    m+1 ≤ Fintype.card ι := by
  obtain ⟨i,_⟩ := C.covers (EuclideanSpace.single ⟨0,hm⟩ 1)
    (by rw [EuclideanSpace.norm_single,norm_one])
  letI : Nonempty ι := ⟨i⟩
  exact C.coned.min_labels

end

/-! ### 60. Existence and minimality of the Borsuk number -/

section
set_option maxHeartbeats 400000

/-- A number of colors works if one can color every bounded set of positive
diameter. No uniform choice of a coloring across different sets is required. -/
noncomputable def Admissible (d n : ℕ) : Prop :=
  ∀ S : Set (V d), Bornology.IsBounded S → 0 < diam S → PartitionBound n S

/-- Finiteness in every dimension. Cover the normalized unit ball by a fixed
finite family of balls of radius 1/3, then use any input point as origin. -/
theorem admissible_exists (d : ℕ) : ∃ n, Admissible d n := by
  let U := closedBall (0:V d) 1
  obtain ⟨t,_,ht,hu⟩ := (isCompact_closedBall (0:V d) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/3)
  letI : Fintype t := ht.fintype
  have cov : Covered (Fintype.card t + 1) 1 U := by
    apply Covered.build (ι := t) (Nat.le_succ _) (fun p => closedBall p.val (1/3))
    · intro p
      refine ⟨isCompact_closedBall _ _,fun x hx y hy => ?_⟩
      linarith only [dist_triangle_right x y p.val,mem_closedBall.mp hx,mem_closedBall.mp hy]
    · intro x hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp (hu hx)
      obtain ⟨hp',he⟩ := mem_iUnion.mp hp
      exact ⟨⟨p,hp'⟩,ball_subset_closedBall he⟩
  refine ⟨Fintype.card t + 1,?_⟩
  intro S hb hd
  rcases S.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · rw [diam_empty] at hd
    exact (lt_irrefl _ hd).elim
  let f := fun x : V d => (diam S)⁻¹ • (x-p)
  have he : ∀ x y, dist (f x) (f y) = dist x y / diam S := by
    intro x y
    unfold f
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),dist_sub_right,
      div_eq_inv_mul]
  apply Covered.partition _ subset_closure hd (Nat.succ_pos _)
  apply cov.pull hb.isCompact_closure f (by unfold f; fun_prop)
  · intro x hx
    have hop : f p = 0 := by simp [f]
    apply mem_closedBall.mpr
    rw [← hop,he,div_le_one hd,← diam_closure]
    exact dist_le_diam_of_mem hb.isCompact_closure.isBounded hx (subset_closure hp)
  · intro x _ y _ hh
    rwa [he,div_lt_one hd] at hh

/-- The Borsuk number and both directions of its defining minimum. -/
noncomputable def b (d : ℕ) : ℕ := sInf {n | Admissible d n}

theorem b_works (d : ℕ) : Admissible d (b d) :=
  Nat.sInf_mem (s := {n | Admissible d n}) (admissible_exists d)

theorem b_le {d n : ℕ} (h : Admissible d n) : b d ≤ n :=
  Nat.sInf_le (s := {k | Admissible d k}) h

theorem b8_le_47 : b 8 ≤ 47 := b_le fun _ hb hd => borsuk8 hb hd
theorem b4_le_7 : b 4 ≤ 7 := b_le fun _ hb hd => borsuk4 hb hd
theorem b5_le_11 : b 5 ≤ 11 := b_le fun _ hb hd => borsuk5 hb hd
theorem b6_le_19 : b 6 ≤ 19 := b_le fun _ hb hd => borsuk6 hb hd
theorem b7_le_35 : b 7 ≤ 35 := b_le fun _ hb hd => borsuk7 hb hd

end

/-! ### 61. Minimum spherical covers and the dimension formula -/

section
set_option maxHeartbeats 300000

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- Intersect a cone family with the sphere and enumerate its labels. -/
noncomputable def Fan.onSphere (C : Fan m ι) : SphereCover m (Fin (Fintype.card ι)) where
  patch i := C.cell ((Fintype.equivFin ι).symm i) ∩ {x | ‖x‖ = 1}
  closed _ := (C.closed _).inter (isClosed_eq continuous_norm continuous_const)
  unit _ _ hx := hx.2
  covers x hx := by
    obtain ⟨i,hi⟩ := C.covers x
    refine ⟨(Fintype.equivFin ι) i,?_,hx⟩
    rwa [Equiv.symm_apply_apply]
  nonnegative _ x hx y hy := C.acute _ x hx.1 y hy.1

/-- Minimum number of closed nonobtuse cells covering the unit sphere. -/
noncomputable def N (m : ℕ) : ℕ := sInf {n | Nonempty (SphereCover m (Fin n))}

theorem N_works (m : ℕ) : Nonempty (SphereCover m (Fin (N m))) :=
  Nat.sInf_mem (s := {n | Nonempty (SphereCover m (Fin n))})
    ⟨_,⟨(orthants m).onSphere⟩⟩

theorem N_le (C : Fan m ι) : N m ≤ Fintype.card ι :=
  Nat.sInf_le (s := {n | Nonempty (SphereCover m (Fin n))}) ⟨C.onSphere⟩

theorem N6_le_44 : N 6 ≤ 44 := by
  simpa only [Six.count] using N_le Six.fan

theorem N_le_orthants (m : ℕ) : N m ≤ 2^m := by
  simpa only [count_signs] using N_le (orthants m)

theorem SphereCover.parts (C : SphereCover m ι) (hm : 0 < m) (hd : m+2 ≤ 8)
    {S : Set (V (m+2))} (hb : Bornology.IsBounded S) (hdiam : 0 < diam S) :
    PartitionBound (Fintype.card ι+3) S :=
  C.partition hd (C.min_labels hm) hb hdiam

theorem SphereCover.two_caps (C : SphereCover m ι) (hm : 0 < m)
    {S : Set (V (m+2))} (hb : Bornology.IsBounded S) (hdiam : 0 < diam S)
    (hpq : HasContactPair S) : PartitionBound (Fintype.card ι+2) S :=
  C.contacts (C.min_labels hm) hb hdiam hpq

/-- The minimum-cell formulation with no cardinality premise. -/
theorem b_le_N_add_three {d : ℕ} (hlo : 4 ≤ d) (hhi : d ≤ 8) :
    b d ≤ N (d-2) + 3 := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨C⟩ := N_works m
  apply b_le
  intro S hb hdiam
  simpa only [Fintype.card_fin] using C.parts (by omega) hhi hb hdiam

/-- Dimension-unrestricted contact improvement for d ≥ 4. -/
theorem contact_N_add_two {d : ℕ} (hlo : 4 ≤ d)
    {S : Set (V d)} (hb : Bornology.IsBounded S) (hdiam : 0 < diam S)
    (hpq : HasContactPair S) : PartitionBound (N (d-2)+2) S := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨C⟩ := N_works m
  simpa only [Fintype.card_fin] using C.two_caps (by omega) hb hdiam hpq

/-- An independent route to the same numerical conclusion using the
arbitrary-cell proof of Appendix A. -/
theorem b8_via_N : b 8 ≤ 47 :=
  (b_le_N_add_three (d := 8) (by decide) (by decide)).trans
    (Nat.add_le_add_right N6_le_44 3)

end

/-! ## X. Supplementary exact checks in Appendix B -/

/-! ### 62. An independent check over 256 rational intervals -/

section
set_option maxHeartbeats 1200000

namespace GridCheck

/-! Independent interval check of the side margin from the supplementary
Python audit. Use common denominator 6144 for endpoints and 6144^4 for the
final squared slack. The geometric proof uses the two quartic identities. -/

noncomputable def p (i : ℕ) : ℤ := 768 + 5 * (i:ℤ)
noncomputable def rad (i : ℕ) : ℤ := 7 * (6144 - 3 * p i)
noncomputable def sq (i : ℕ) : ℤ := (8 * (p i + 5)) ^ 2
noncomputable def delta (i : ℕ) : ℤ := (9 * (6144 + p i) - rad i) * 6144 - sq i
noncomputable def margin (i : ℕ) : ℤ := delta i ^ 2 - 4 * sq i * rad i * 6144

theorem grid : (List.range 256).all (fun i =>
    decide (0 ≤ rad i ∧ 0 < delta i ∧ 401164043616256 ≤ margin i)) = true ∧
    margin 109 = 401164043616256 ∧ p 0 * 8 = 6144 ∧ p 256 * 3 = 6144 := by
  decide +kernel

noncomputable def left (i : ℕ) : ℝ := (p i : ℝ) / 6144

theorem bridge (i : ℕ) :
    let r := 7 * (1-3*left i)
    let t := (8 * left (i+1))^2
    let d := 9 * (1+left i) - r - t
    r = (rad i : ℝ) / 6144 ∧ d = (delta i : ℝ) / 6144^2 ∧
    d^2 - 4*t*r = (margin i : ℝ) / 6144^4 := by
  dsimp only [left,margin,delta,sq,rad,p]
  push_cast
  constructor
  · ring
  exact ⟨by ring,by ring⟩

theorem squared_slack {i : ℕ} (hi : i < 256) :
    let r := 7 * (1-3*left i)
    let t := (8 * left (i+1))^2
    let d := 9 * (1+left i) - r - t
    0 ≤ r ∧ 0 < d ∧ 6121277521/21743271936 ≤ d^2 - 4*t*r := by
  have h := of_decide_eq_true ((List.all_eq_true.mp grid.1) i (List.mem_range.mpr hi))
  obtain ⟨hr,hd,hm⟩ := h
  have hr' : (0:ℝ) ≤ rad i := by exact_mod_cast hr
  have hd' : (0:ℝ) < delta i := by exact_mod_cast hd
  have hm' : (401164043616256:ℝ) ≤ margin i := by exact_mod_cast hm
  obtain ⟨ha,hb,hc⟩ := bridge i
  dsimp only
  rw [hc,hb,ha]
  exact ⟨by positivity,by positivity,by linarith only [hm']⟩

theorem minimum :
    (margin 109 : ℝ) / 6144^4 = 6121277521/21743271936 := by
  rw [grid.2.1]
  norm_num
end GridCheck

end

/-! ### 63. Integer dot products on both prototype lists -/

section
set_option maxHeartbeats 1000000

namespace RayCheck

/-! Integer cross-check for the two prototype ray lists. All other labels
are obtained by signed coordinate permutations preserving dot products.
The real-vector proof of the fan does not depend on this computation. -/

abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

noncomputable def row (v : ℕ → ℤ) : Row := ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩

noncomputable def dot (x y : Row) :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2.1*y.2.2.2.1 + x.2.2.2.2.1*y.2.2.2.2.1 + x.2.2.2.2.2*y.2.2.2.2.2

noncomputable def signs : List ℤ := [1,-1]

/-- Representative positive first axis. It has the unit ray, the ten
signed pair rays and the sixteen odd sign choices on the full rays. -/
noncomputable def axisRows : List Row :=
  ⟨1,0,0,0,0,0⟩ ::
  ((List.range' 1 5).flatMap fun j => signs.map fun b =>
    row fun i => if i = 0 then 1 else if i = j then b else 0) ++
  (signs.flatMap fun b => signs.flatMap fun c => signs.flatMap fun d => signs.map fun e =>
    ⟨2,b,c,d,e,-(b*c*d*e)⟩)

/-- Representative all-positive word. Include the fifteen pair rays,
the six single sign changes, and thirty rays with a distinct doubled entry. -/
noncomputable def wordRows : List Row :=
  ((List.range 6).flatMap fun j => ((List.range 6).filter (fun k => j < k)).map fun k =>
    row fun i => if i = j ∨ i = k then 1 else 0) ++
  ((List.range 6).map fun j => row fun i => if i = j then -1 else 1) ++
  ((List.range 6).flatMap fun j => ((List.range 6).filter (fun k => j ≠ k)).map fun k =>
    row fun i => if i = j then -1 else if i = k then 2 else 1)

noncomputable def checks (r : List Row) := r.all (fun x => r.all fun y => decide (0 ≤ dot x y))

noncomputable def zeros (r : List Row) := (r.map fun x => r.countP (fun y => dot x y == 0)).sum

theorem axis : axisRows.length = 27 ∧ axisRows.Nodup ∧
    checks axisRows = true ∧ zeros axisRows = 10 := by decide +kernel

theorem word : wordRows.length = 51 ∧ wordRows.Nodup ∧
    checks wordRows = true ∧ zeros wordRows = 420 := by decide +kernel

theorem totals :
    12*axisRows.length^2 + 32*wordRows.length^2 = 91980 ∧
    12*zeros axisRows + 32*zeros wordRows = 13560 ∧
    checks axisRows = true ∧ checks wordRows = true := by
  rw [axis.1,word.1,axis.2.2.2,word.2.2.2,axis.2.2.1,word.2.2.1]
  decide
end RayCheck

end

/-! ### 64. Integer certificates for label membership -/

section
set_option maxHeartbeats 2000000

namespace RayCheck
open Six

/-! Translate integer row certificates to the actual geometric labels. -/

noncomputable def coord (x : Row) : I → ℤ := ![x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2]

noncomputable def realRow (x : Row) : V 6 :=
  (WithLp.equiv 2 _).symm fun i => ((coord x i) : ℝ)

theorem real_dot (x y : Row) : ⟪realRow x,realRow y⟫ = (dot x y : ℝ) := by
  rw [inner_V,Fin.sum_univ_six]
  unfold dot
  push_cast
  rfl

theorem real_inj : Function.Injective realRow := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩ he
  have h₀ : ∀ t, coord ⟨a,b,c,d,e,f⟩ t = coord ⟨g,h,i,j,k,l⟩ t := by
    intro t
    have hh : ((coord ⟨a,b,c,d,e,f⟩ t) : ℝ) = (coord ⟨g,h,i,j,k,l⟩ t : ℝ) :=
      congrArg (fun v : V 6 => v t) he
    exact_mod_cast hh
  have ha : a = g := h₀ 0
  have hb : b = h := h₀ 1
  have hc : c = i := h₀ 2
  have hd : d = j := h₀ 3
  have he' : e = k := h₀ 4
  have hf : f = l := h₀ 5
  rw [ha,hb,hc,hd,he',hf]

noncomputable def pattern (x : Row) : Word6 := fun i => decide (coord x i < 0)

noncomputable def sgn (x : Row) (i : I) : ℤ := if pattern x i then -1 else 1
noncomputable def amount (x : Row) (i : I) : ℤ := sgn x i * coord x i

noncomputable def even (x : Row) := decide
  (sgn x 0 * sgn x 1 * sgn x 2 * sgn x 3 * sgn x 4 * sgn x 5 = 1)

noncomputable def bill (x : Row) (j i : I) : ℤ :=
  amount x 0 + amount x 1 + amount x 2 + amount x 3 + amount x 4 + amount x 5 -
    amount x i - (if even x then 0 else 3) * amount x j

noncomputable def atMin (x : Row) (j : I) : Bool :=
  (List.finRange 6).all fun i => decide (0 ≤ amount x i ∧ amount x j ≤ amount x i)

noncomputable def testAxis (x : Row) (j : I) : Bool :=
  atMin x j && decide (pattern x 0 = false ∧ bill x j 0 ≤ amount x 0)

noncomputable def testWord (x : Row) (j : I) : Bool :=
  atMin x j && (List.finRange 6).all (fun i =>
    decide (amount x i ≤ bill x j i ∧
      (if even x then pattern x i else flip (pattern x) j i) = false))

theorem tests :
    (axisRows.all fun x => (List.finRange 6).any (testAxis x)) = true ∧
    (wordRows.all fun x => (List.finRange 6).any (testWord x)) = true := by
  decide +kernel

end RayCheck

end

/-! ### 65. Lifting the certificates to the real cells -/

section
set_option maxHeartbeats 2000000

namespace RayCheck
open Six

theorem even_eq (x : Row) : even x = true ↔ parity (pattern x) = 1 := by
  have h : ∀ i, sign (pattern x i) = (sgn x i : ℝ) := by
    intro i
    simp [sign,sgn]
  rw [even,decide_eq_true_eq,parity,Fin.prod_univ_six]
  simp only [h]
  norm_cast

theorem amount_eq (x : Row) (i : I) :
    mag (pattern x) (realRow x) i = (amount x i : ℝ) := by
  rw [mag_eq,amount,Int.cast_mul]
  have h : sign (pattern x i) = (sgn x i : ℝ) := by simp [sign,sgn]
  rw [h]
  rfl

theorem bill_eq (x : Row) (j i : I) :
    excess (pattern x) j i (realRow x) = (bill x j i : ℝ) := by
  rw [excess,total,off,Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_six]
  simp only [bill,tax,amount_eq,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ite,
    Int.cast_zero,Int.cast_ofNat,even_eq]

theorem minSign {x : Row} {j : I} (h : atMin x j = true) :
    MinSign (pattern x) j (realRow x) := by
  have h' := fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange _))
  constructor
  · intro i
    rw [amount_eq]
    exact_mod_cast (h' i).1
  · intro i
    rw [amount_eq,amount_eq]
    exact_mod_cast (h' i).2

noncomputable def white : EvenWord :=
  ⟨fun _ => false,by simp [parity,sign]⟩

theorem in_axis {x : Row} (hx : x ∈ axisRows) : Axis 0 false (realRow x) := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp tests.1 x hx)
  obtain ⟨hm,he⟩ := Bool.and_eq_true _ _ |>.mp hj
  obtain ⟨hb,hc⟩ := of_decide_eq_true he
  refine ⟨pattern x,j,hb,minSign hm,?_⟩
  rw [bill_eq,amount_eq]
  exact_mod_cast hc

theorem in_word {x : Row} (hx : x ∈ wordRows) : Word white (realRow x) := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp tests.2 x hx)
  obtain ⟨hm,he⟩ := Bool.and_eq_true _ _ |>.mp hj
  have ht := fun i => of_decide_eq_true (List.all_eq_true.mp he i (List.mem_finRange _))
  refine ⟨pattern x,j,?_,minSign hm,?_⟩
  · funext i
    have h := (ht i).2
    simp only [even_eq] at h
    rw [output,ite_apply]
    exact h
  · intro i
    rw [amount_eq,bill_eq]
    exact_mod_cast (ht i).1

end RayCheck

end

/-! ### 66. Signed permutations preserve the inequalities -/

section
set_option maxHeartbeats 2000000

namespace RayCheck
open Six

/-! Signed permutations act on the checker and the real cones together. -/

variable (π : Equiv.Perm I) (ρ : EvenWord)

noncomputable def transform (x : V 6) : V 6 :=
  (WithLp.equiv 2 _).symm fun i => sign (ρ.1 i) * x (π i)

noncomputable def twist (σ : Word6) : Word6 := fun i => Bool.xor (σ (π i)) (ρ.1 i)

theorem sign_twist (σ : Word6) (i : I) :
    sign (twist π ρ σ i) = sign (σ (π i)) * sign (ρ.1 i) := by
  unfold twist
  cases σ (π i) <;> cases ρ.1 i <;> norm_num [sign]

theorem twist_parity (σ : Word6) : parity (twist π ρ σ) = parity σ := by
  simp only [parity,sign_twist,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp π (fun i => sign (σ i))]
  change parity σ * parity ρ.val = parity σ
  rw [ρ.2,mul_one]

theorem transform_dot (x y : V 6) :
    ⟪transform π ρ x,transform π ρ y⟫ = ⟪x,y⟫ := by
  rw [inner_V,inner_V,← Equiv.sum_comp π (fun i => x i * y i)]
  apply Finset.sum_congr rfl
  intro i _
  change sign (ρ.1 i)*x (π i)*(sign (ρ.1 i)*y (π i)) = _
  cases ρ.1 i <;> simp [sign]

theorem transform_inj : Function.Injective (transform π ρ) := by
  intro x y h
  apply PiLp.ext
  intro j
  obtain ⟨i,rfl⟩ := π.surjective j
  have h' : sign (ρ.1 i)*x (π i) = sign (ρ.1 i)*y (π i) :=
    congrArg (fun v : V 6 => v i) h
  cases hs : ρ.1 i <;> simpa [hs,sign] using h'

theorem transform_mag (σ : Word6) (x : V 6) (i : I) :
    mag (twist π ρ σ) (transform π ρ x) i = mag σ x (π i) := by
  rw [mag_eq,mag_eq,sign_twist]
  change sign (σ (π i))*sign (ρ.1 i)*(sign (ρ.1 i)*x (π i)) = _
  cases ρ.1 i <;> simp [sign]

theorem transform_min {σ : Word6} {x : V 6} {j : I} (h : MinSign σ j x) :
    MinSign (twist π ρ σ) (π.symm j) (transform π ρ x) := by
  constructor
  · intro i
    rw [transform_mag]
    exact h.fits _
  · intro i
    rw [transform_mag,transform_mag,π.apply_symm_apply]
    exact h.least _

theorem transform_excess (σ : Word6) (x : V 6) (i j : I) :
    excess (twist π ρ σ) (π.symm j) i (transform π ρ x) = excess σ j (π i) x := by
  simp only [excess,tax,twist_parity,total,off,Finset.sum_erase_eq_sub (Finset.mem_univ _),
    transform_mag,π.apply_symm_apply]
  rw [Equiv.sum_comp π (mag σ x)]

end RayCheck

end

/-! ### 67. Transport to each of the 44 labels -/

section
set_option maxHeartbeats 2000000

namespace RayCheck
open Six

noncomputable def uniformMask (b : Bool) : EvenWord :=
  ⟨fun _ => b,by rw [parity,Fin.prod_univ_six]; cases b <;> norm_num [sign]⟩

theorem transformed_axis (i : I) (b : Bool) {x : V 6} (h : Axis 0 false x) :
    Axis i b (transform (Equiv.swap i 0) (uniformMask b) x) := by
  obtain ⟨σ,j,hb,hs,ha⟩ := h
  let π := Equiv.swap i 0
  refine ⟨twist π (uniformMask b) σ,π.symm j,?_,transform_min π _ hs,?_⟩
  · simp [twist,π,hb,uniformMask]
  · rw [transform_excess,transform_mag]
    simpa [π] using ha

theorem transformed_word (ρ : EvenWord) {x : V 6} (h : Word white x) :
    Word ρ (transform (Equiv.refl I) ρ x) := by
  obtain ⟨σ,j,he,hs,hb⟩ := h
  let π := Equiv.refl I
  refine ⟨twist π ρ σ,π.symm j,?_,transform_min π _ hs,?_⟩
  · funext i
    have hh : output σ j i = false := congrArg (fun a : Word6 => a i) he
    simp only [output,twist_parity,ite_apply] at hh ⊢
    by_cases hp : parity σ = 1
    · simp [hp] at hh
      simp [hp,twist,π,hh]
    · simp [hp] at hh
      by_cases hi : i = j
      · subst i
        simp at hh
        simp [hp,twist,π,hh]
      · rw [flip_ne _ hi] at hh
        simp [hp,flip_ne _ hi,twist,π,hh]
  · intro i
    rw [transform_mag,transform_excess]
    exact hb _

noncomputable def rotateRows (l : Label) : V 6 → V 6 :=
  Sum.elim (fun q => transform (Equiv.swap q.1 0) (uniformMask q.2))
    (transform (Equiv.refl I)) l

noncomputable def source (l : Label) : List Row := Sum.elim (fun _ => axisRows) (fun _ => wordRows) l

noncomputable def vector (l : Label) (x : Row) : V 6 := rotateRows l (realRow x)

theorem vector_inj (l : Label) : Function.Injective (vector l) := by
  cases l <;> exact (transform_inj _ _).comp real_inj

theorem vector_dot (l : Label) (x y : Row) :
    ⟪vector l x,vector l y⟫ = (dot x y : ℝ) := by
  cases l <;> exact (transform_dot _ _ _ _).trans (real_dot x y)

theorem vector_in_cell (l : Label) {x : Row} (hx : x ∈ source l) :
    vector l x ∈ fan.cell l := by
  rcases l with ⟨i,b⟩|ρ
  · exact transformed_axis i b (in_axis hx)
  · exact transformed_word ρ (in_word hx)

end RayCheck

end

/-! ### 68. Ordered pairs and zero products in the real cells -/

section
set_option maxHeartbeats 2000000

namespace RayCheck
open Six

/-- Enumerated rows as real vectors, for each of the actual 44 labels. -/
noncomputable def rows (l : Label) : List (V 6) := (source l).map (vector l)

noncomputable def zeroCount (r : List (V 6)) : ℕ :=
  (r.map fun x => r.countP fun y => decide (⟪x,y⟫ = 0)).sum

theorem zeroCount_eq (l : Label) : zeroCount (rows l) = zeros (source l) := by
  simp only [zeroCount,rows,zeros,List.map_map,List.countP_map,Function.comp_def]
  congr 2
  funext x
  apply List.countP_congr
  intro y _
  simp only [Function.comp_apply,decide_eq_true_eq,beq_iff_eq]
  rw [vector_dot]
  norm_cast

theorem actual (l : Label) :
    (rows l).Nodup ∧ (∀ x ∈ rows l, x ∈ fan.cell l) ∧
    (∀ x ∈ rows l, ∀ y ∈ rows l, 0 ≤ ⟪x,y⟫) := by
  have h : ∀ x ∈ rows l, x ∈ fan.cell l := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact vector_in_cell l hr
  refine ⟨List.Nodup.map (vector_inj l) ?_,h,
    fun x hx y hy => fan.acute l x (h x hx) y (h y hy)⟩
  cases l
  · exact axis.2.1
  · exact word.2.1

theorem all_labels :
    (∑ l : Label, (rows l).length ^ 2) = 91980 ∧
    (∑ l : Label, zeroCount (rows l)) = 13560 := by
  simp only [zeroCount_eq]
  simp only [Fintype.sum_sum_type,rows,source,Sum.elim_inl,Sum.elim_inr,
    List.length_map,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    even_count,axis.1,word.1,axis.2.2.2,word.2.2.2]
  norm_num [I]

end RayCheck

end

end Borsuk47
end
