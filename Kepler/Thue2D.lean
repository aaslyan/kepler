module

public import Kepler.Packing
public import Kepler.ClosePackings
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Convex.Deriv

/-!
# Thue's 2D General (Non-Lattice) Kepler Theorem (1892 / Fejes Tóth 1940)

We prove that **every** unit-disk packing `S ⊆ ℝ²` (not necessarily a lattice or periodic packing!)
satisfies the explicit finite-radius bound
`packingDensityAt 2 S R ≤ (π / √12) * ((R + 1 + 2 / √3) / R) ^ 2` for all `R > 0`,
and therefore has asymptotic upper packing density
`upperDensity 2 S ≤ π / √12`,
matching the exact density `π / √12` of the 2D hexagonal lattice (`hexPacking`).

## Proof Outline (Truncated Voronoi Cells)
For each packing center `p ∈ S`, let `R₀ = 2 / √3` and define its truncated Voronoi cell
`truncVoronoi S p = { x ∈ B(p, R₀) | ∀ q ∈ S, q ≠ p → dist x p < dist x q }`.
1. The sets `truncVoronoi S p` (`p ∈ S`) are pairwise disjoint and measurable.
2. For each neighbor `q ∈ S \ {p}` with `dist p q < 2 R₀`, the circular cap
   `cap p q = { x ∈ B(p, R₀) | dist x q ≤ dist x p }` is disjoint from `cap p q'` for `q' ≠ q`
   by the inner-product identity
   `‖u₀ - u₁‖² + ‖u₁ - u₂‖² + ‖u₂ - u₀‖² + ‖u₀ + u₁ + u₂‖² = 3(‖u₀‖² + ‖u₁‖² + ‖u₂‖²)`.
3. Consequently the open circle arcs of half-angle `θ_q = arccos(dist p q / (2 R₀)) ∈ (0, π / 6]`
   are pairwise disjoint in `[0, 2π)`, giving `∑_q θ_q ≤ π`.
4. By isometric rotation, Tonelli's theorem, and the Fundamental Theorem of Calculus,
   `volume (cap p q) = ENNReal.ofReal (R₀² * (θ_q - sin θ_q * cos θ_q))`.
5. Concavity of `sin` on `[0, π]` gives `θ_q - sin θ_q * cos θ_q ≤ (θ_q / (π / 6)) * (π / 6 - √3 / 4)`,
   so `∑_q volume (cap p q) ≤ π R₀² - 2√3` and therefore `volume (truncVoronoi S p) ≥ 2√3`.
-/

@[expose] public section

namespace Kepler

open MeasureTheory Filter Topology

noncomputable section

/-! ### Part 1: Truncation Radius, Truncated Voronoi Cells, and Cap Disjointness -/

/-- The critical truncation radius `R₀ = 2 / √3` (circumradius of an equilateral triangle of side 2). -/
def R0 : ℝ := 2 / √3

theorem R0_pos : 0 < R0 := by
  unfold R0; positivity

theorem R0_sq : R0 ^ 2 = 4 / 3 := by
  unfold R0
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem one_lt_R0 : 1 < R0 := by
  unfold R0
  rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  have : √3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Truncated open Voronoi cell of a center `p` with respect to a packing `S`:
points strictly inside `B(p, R₀)` that are strictly closer to `p` than to any other center in `S`. -/
def truncVoronoi (S : Set (Euc 2)) (p : Euc 2) : Set (Euc 2) :=
  { x : Euc 2 | dist x p < R0 ∧ ∀ q ∈ S, q ≠ p → dist x p < dist x q }

/-- The circular cap of `B(p, R₀)` cut off by the perpendicular bisector of `p` and `q`. -/
def cap (p q : Euc 2) : Set (Euc 2) :=
  { x : Euc 2 | dist x p < R0 ∧ dist x q ≤ dist x p }

/-- Neighbors of `p` in `S` whose perpendicular bisector meets `B(p, R₀)`. -/
def neighbors (S : Set (Euc 2)) (p : Euc 2) : Set (Euc 2) :=
  { q ∈ S | q ≠ p ∧ dist p q < 2 * R0 }

theorem truncVoronoi_subset_ball (S : Set (Euc 2)) (p : Euc 2) :
    truncVoronoi S p ⊆ Metric.ball p R0 :=
  fun _ hx => hx.1

theorem truncVoronoi_pairwiseDisjoint (S : Set (Euc 2)) :
    S.PairwiseDisjoint (truncVoronoi S) := by
  intro p hp q hq hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxp hxq
  have h1 : dist x p < dist x q := hxp.2 q hq hne.symm
  have h2 : dist x q < dist x p := hxq.2 p hp hne
  linarith

theorem neighbors_finite {S : Set (Euc 2)} (hS : IsPacking S) (p : Euc 2) :
    (neighbors S p).Finite := by
  refine (hS.finite_inter_ball (by omega) (dist p 0 + 2 * R0)).subset ?_
  intro q hq
  refine ⟨hq.1, ?_⟩
  rw [Metric.mem_ball]
  have htri : dist q 0 ≤ dist q p + dist p 0 := dist_triangle q p 0
  rw [dist_comm q p] at htri
  linarith [hq.2.2]

theorem measurableSet_cap (p q : Euc 2) : MeasurableSet (cap p q) := by
  have heq : cap p q = Metric.ball p R0 ∩ { x : Euc 2 | dist x q ≤ dist x p } := rfl
  rw [heq]
  exact measurableSet_ball.inter
    (isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).measurableSet

theorem truncVoronoi_eq_ball_sdiff (S : Set (Euc 2)) (p : Euc 2) :
    truncVoronoi S p = Metric.ball p R0 \ ⋃ q ∈ neighbors S p, cap p q := by
  ext x
  simp only [truncVoronoi, Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Set.mem_iUnion, cap,
    neighbors, not_exists, not_and]
  constructor
  · rintro ⟨hxR, hcloser⟩
    refine ⟨hxR, fun q hq _ => ?_⟩
    exact not_le.mpr (hcloser q hq.1 hq.2.1)
  · rintro ⟨hxR, hnotcap⟩
    refine ⟨hxR, fun q hq hne => ?_⟩
    by_cases hnear : dist p q < 2 * R0
    · exact lt_of_not_ge (hnotcap q ⟨hq, hne, hnear⟩ hxR)
    · push Not at hnear
      have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
      rw [dist_comm p x] at htri
      linarith

theorem measurableSet_truncVoronoi {S : Set (Euc 2)} (hS : IsPacking S) (p : Euc 2) :
    MeasurableSet (truncVoronoi S p) := by
  rw [truncVoronoi_eq_ball_sdiff]
  refine measurableSet_ball.diff ?_
  exact MeasurableSet.biUnion (neighbors_finite hS p).countable fun q _ => measurableSet_cap p q

/-- **Key 3-point identity**: In any real inner product space,
`‖u₀ - u₁‖² + ‖u₁ - u₂‖² + ‖u₂ - u₀‖² + ‖u₀ + u₁ + u₂‖² = 3 (‖u₀‖² + ‖u₁‖² + ‖u₂‖²)`. -/
private theorem three_point_norm_sq_id (u₀ u₁ u₂ : Euc 2) :
    ‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2 + ‖u₀ + u₁ + u₂‖ ^ 2 =
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  have hsq : ∀ v : Euc 2, ‖v‖ ^ 2 = @inner ℝ (Euc 2) _ v v := fun v =>
    (real_inner_self_eq_norm_sq v).symm
  simp only [hsq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  have h10 : @inner ℝ (Euc 2) _ u₁ u₀ = @inner ℝ (Euc 2) _ u₀ u₁ := real_inner_comm _ _
  have h20 : @inner ℝ (Euc 2) _ u₂ u₀ = @inner ℝ (Euc 2) _ u₀ u₂ := real_inner_comm _ _
  have h21 : @inner ℝ (Euc 2) _ u₂ u₁ = @inner ℝ (Euc 2) _ u₁ u₂ := real_inner_comm _ _
  rw [h10, h20, h21]
  ring

/-- **Pairwise Disjointness of Neighbor Caps**: Distinct neighbors `q₁ ≠ q₂` of `p` in a unit-disk
packing cut off completely disjoint circular caps inside `B(p, R₀)`. -/
theorem disjoint_cap {S : Set (Euc 2)} (hS : IsPacking S) {p q₁ q₂ : Euc 2}
    (hp : p ∈ S) (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S)
    (h1p : q₁ ≠ p) (h2p : q₂ ≠ p) (h12 : q₁ ≠ q₂) :
    Disjoint (cap p q₁) (cap p q₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxR, hx1⟩ ⟨_, hx2⟩
  let u₀ : Euc 2 := p - x
  let u₁ : Euc 2 := q₁ - x
  let u₂ : Euc 2 := q₂ - x
  have hu₀ : ‖u₀‖ < R0 := by simpa [u₀, dist_eq_norm, norm_sub_rev] using hxR
  have hu₁ : ‖u₁‖ < R0 := lt_of_le_of_lt (by simpa [u₁, dist_eq_norm, norm_sub_rev] using hx1) hxR
  have hu₂ : ‖u₂‖ < R0 := lt_of_le_of_lt (by simpa [u₂, dist_eq_norm, norm_sub_rev] using hx2) hxR
  have hu₀_sq : ‖u₀‖ ^ 2 < 4 / 3 := by
    rw [← R0_sq]; nlinarith [norm_nonneg u₀, R0_pos]
  have hu₁_sq : ‖u₁‖ ^ 2 < 4 / 3 := by
    rw [← R0_sq]; nlinarith [norm_nonneg u₁, R0_pos]
  have hu₂_sq : ‖u₂‖ ^ 2 < 4 / 3 := by
    rw [← R0_sq]; nlinarith [norm_nonneg u₂, R0_pos]
  have hd01 : 4 ≤ ‖u₀ - u₁‖ ^ 2 := by
    have h1 : u₀ - u₁ = p - q₁ := by dsimp [u₀, u₁]; abel
    have h2 : 2 ≤ ‖u₀ - u₁‖ := by rw [h1, ← dist_eq_norm]; exact hS p hp q₁ hq₁ h1p.symm
    nlinarith
  have hd12 : 4 ≤ ‖u₁ - u₂‖ ^ 2 := by
    have h1 : u₁ - u₂ = q₁ - q₂ := by dsimp [u₁, u₂]; abel
    have h2 : 2 ≤ ‖u₁ - u₂‖ := by rw [h1, ← dist_eq_norm]; exact hS q₁ hq₁ q₂ hq₂ h12
    nlinarith
  have hd20 : 4 ≤ ‖u₂ - u₀‖ ^ 2 := by
    have h1 : u₂ - u₀ = q₂ - p := by dsimp [u₂, u₀]; abel
    have h2 : 2 ≤ ‖u₂ - u₀‖ := by rw [h1, ← dist_eq_norm]; exact hS q₂ hq₂ p hp h2p
    nlinarith
  have hid := three_point_norm_sq_id u₀ u₁ u₂
  have hnn : 0 ≤ ‖u₀ + u₁ + u₂‖ ^ 2 := sq_nonneg _
  linarith

/-! ### Part 2: Angular Half-Widths and the Total Angle Bound `∑ θ_q ≤ π` -/

/-- Half-angle `θ(p, q) = arccos(dist p q / (2 * R₀))` of the circular cap `cap p q`. -/
def capAngle (p q : Euc 2) : ℝ :=
  Real.arccos (dist p q / (2 * R0))

theorem capAngle_bounds {p q : Euc 2} (hlo : 2 ≤ dist p q) (hhi : dist p q < 2 * R0) :
    0 < capAngle p q ∧ capAngle p q ≤ Real.pi / 6 := by
  unfold capAngle
  have h2R0 : 0 < 2 * R0 := by linarith [R0_pos]
  have hc_lt1 : dist p q / (2 * R0) < 1 := (div_lt_one h2R0).mpr hhi
  have hc_ge : √3 / 2 ≤ dist p q / (2 * R0) := by
    have h1 : 1 / R0 = √3 / 2 := by unfold R0; field_simp
    have h2 : 2 / (2 * R0) = √3 / 2 := by rw [← h1]; ring
    calc √3 / 2 = 2 / (2 * R0) := h2.symm
      _ ≤ dist p q / (2 * R0) := div_le_div_of_nonneg_right hlo (le_of_lt h2R0)
  have hc_mem : dist p q / (2 * R0) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [Real.sqrt_nonneg 3], le_of_lt hc_lt1⟩
  constructor
  · rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos hc_mem ⟨by norm_num, le_rfl⟩ hc_lt1
  · have hcos_pi6 : Real.cos (Real.pi / 6) = √3 / 2 := Real.cos_pi_div_six
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 6) (by linarith [Real.pi_pos])]
    rw [hcos_pi6]
    exact Real.arccos_le_arccos hc_ge

theorem cos_capAngle {p q : Euc 2} (hlo : 2 ≤ dist p q) (hhi : dist p q < 2 * R0) :
    Real.cos (capAngle p q) = dist p q / (2 * R0) := by
  unfold capAngle
  have h2R0 : 0 < 2 * R0 := by linarith [R0_pos]
  refine Real.cos_arccos ?_ ?_
  · have : 0 ≤ dist p q / (2 * R0) := by positivity
    linarith
  · exact le_of_lt ((div_lt_one h2R0).mpr hhi)

/-- Unit vector `(cos t, sin t)` in `Euc 2`. -/
def unitDir (t : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

theorem norm_unitDir (t : ℝ) : ‖unitDir t‖ = 1 := by
  have hsq : ‖unitDir t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, unitDir, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (unitDir t)]

/-- Open arc in `[0, 2π)` of unit directions pointing into `cap p q`. -/
def capArc (p q : Euc 2) : Set ℝ :=
  { t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    Real.cos (capAngle p q) < @inner ℝ (Euc 2) _ (unitDir t) ((dist p q)⁻¹ • (q - p)) }

theorem measurableSet_capArc (p q : Euc 2) : MeasurableSet (capArc p q) := by
  have hcont : Continuous fun t : ℝ => @inner ℝ (Euc 2) _ (unitDir t) ((dist p q)⁻¹ • (q - p)) := by
    have hunit : Continuous unitDir := by
      have h1 : Continuous fun t : ℝ => (![Real.cos t, Real.sin t] : Fin 2 → ℝ) := by
        rw [continuous_pi_iff]
        intro i; fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
      exact (PiLp.continuous_toLp 2 _).comp h1
    exact hunit.inner continuous_const
  exact measurableSet_Ico.inter (isOpen_lt continuous_const hcont).measurableSet

theorem disjoint_capArc {S : Set (Euc 2)} (hS : IsPacking S) {p q₁ q₂ : Euc 2}
    (hp : p ∈ S) (hq₁ : q₁ ∈ neighbors S p) (hq₂ : q₂ ∈ neighbors S p) (h12 : q₁ ≠ q₂) :
    Disjoint (capArc p q₁) (capArc p q₂) := by
  rw [Set.disjoint_left]
  rintro t ⟨_, ht1⟩ ⟨_, ht2⟩
  have hd1_lo : 2 ≤ dist p q₁ := hS p hp q₁ hq₁.1 hq₁.2.1.symm
  have hd2_lo : 2 ≤ dist p q₂ := hS p hp q₂ hq₂.1 hq₂.2.1.symm
  have hd1_hi : dist p q₁ < 2 * R0 := hq₁.2.2
  have hd2_hi : dist p q₂ < 2 * R0 := hq₂.2.2
  rw [cos_capAngle hd1_lo hd1_hi] at ht1
  rw [cos_capAngle hd2_lo hd2_hi] at ht2
  let e : Euc 2 := unitDir t
  let u₁ : Euc 2 := (dist p q₁)⁻¹ • (q₁ - p)
  let u₂ : Euc 2 := (dist p q₂)⁻¹ • (q₂ - p)
  let s₁ : ℝ := @inner ℝ (Euc 2) _ e u₁
  let s₂ : ℝ := @inner ℝ (Euc 2) _ e u₂
  have hR0_pos : 0 < R0 := R0_pos
  have hd1_pos : 0 < dist p q₁ := by linarith
  have hd2_pos : 0 < dist p q₂ := by linarith
  have hs₁_pos : 0 < s₁ := lt_trans (by positivity) ht1
  have hs₂_pos : 0 < s₂ := lt_trans (by positivity) ht2
  have hr₁_lt : (dist p q₁ / 2) / s₁ < R0 := by
    rw [div_lt_iff₀ hs₁_pos]
    have h2R0 : 0 < 2 * R0 := by linarith [R0_pos]
    have := (div_lt_iff₀ h2R0).mp ht1
    linarith
  have hr₂_lt : (dist p q₂ / 2) / s₂ < R0 := by
    rw [div_lt_iff₀ hs₂_pos]
    have h2R0 : 0 < 2 * R0 := by linarith [R0_pos]
    have := (div_lt_iff₀ h2R0).mp ht2
    linarith
  let r : ℝ := (R0 + max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂)) / 2
  have hr_lt : r < R0 := by
    have hmax : max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂) < R0 := max_lt hr₁_lt hr₂_lt
    dsimp [r]; linarith
  have hr_pos : 0 < r := by
    have h1 : 0 < (dist p q₁ / 2) / s₁ := by positivity
    have hmax : 0 < max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂) := lt_of_lt_of_le h1 (le_max_left _ _)
    dsimp [r]; linarith [R0_pos]
  have hr_gt1 : (dist p q₁ / 2) / s₁ < r := by
    have hmax : max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂) < R0 := max_lt hr₁_lt hr₂_lt
    have hle : (dist p q₁ / 2) / s₁ ≤ max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂) := le_max_left _ _
    dsimp [r]; linarith
  have hr_gt2 : (dist p q₂ / 2) / s₂ < r := by
    have hmax : max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂) < R0 := max_lt hr₁_lt hr₂_lt
    have hle : (dist p q₂ / 2) / s₂ ≤ max ((dist p q₁ / 2) / s₁) ((dist p q₂ / 2) / s₂) := le_max_right _ _
    dsimp [r]; linarith
  let x : Euc 2 := p + r • e
  have hxp : dist x p = r := by
    rw [dist_eq_norm]
    have : x - p = r • e := by dsimp [x]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_unitDir, mul_one]
  have hmem_cap : ∀ q : Euc 2, 2 ≤ dist p q →
      (dist p q / 2) / @inner ℝ (Euc 2) _ e ((dist p q)⁻¹ • (q - p)) < r →
      0 < @inner ℝ (Euc 2) _ e ((dist p q)⁻¹ • (q - p)) →
      x ∈ cap p q := by
    intro q hdq hrg hspos
    refine ⟨by rw [hxp]; exact hr_lt, ?_⟩
    have hdist_pos : 0 < dist p q := by linarith
    have hdist_ne : dist p q ≠ 0 := ne_of_gt hdist_pos
    have hxq_sq : dist x q ^ 2 < dist x p ^ 2 := by
      rw [hxp, dist_eq_norm]
      have hsub : x - q = r • e - (q - p) := by dsimp [x]; abel
      rw [hsub, norm_sub_sq_real]
      have hre : ‖r • e‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_unitDir, mul_one]
      have hqp : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
      have hinner : @inner ℝ (Euc 2) _ (r • e) (q - p) =
          r * dist p q * @inner ℝ (Euc 2) _ e ((dist p q)⁻¹ • (q - p)) := by
        rw [inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        field_simp
      rw [hre, hqp, hinner]
      have hrs : dist p q / 2 < r * @inner ℝ (Euc 2) _ e ((dist p q)⁻¹ • (q - p)) :=
        (div_lt_iff₀ hspos).mp hrg
      nlinarith
    nlinarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
  have hx1 : x ∈ cap p q₁ := hmem_cap q₁ hd1_lo hr_gt1 hs₁_pos
  have hx2 : x ∈ cap p q₂ := hmem_cap q₂ hd2_lo hr_gt2 hs₂_pos
  exact Set.disjoint_left.mp (disjoint_cap hS hp hq₁.1 hq₂.1 hq₁.2.1 hq₂.2.1 h12) hx1 hx2

/-- Every neighbor cap arc `capArc p q` has 1D Lebesgue measure at least `2 * capAngle p q`. -/
theorem volume_capArc_ge {p q : Euc 2} (hlo : 2 ≤ dist p q) (hhi : dist p q < 2 * R0) :
    ENNReal.ofReal (2 * capAngle p q) ≤ volume (capArc p q) := by
  let θ : ℝ := capAngle p q
  obtain ⟨hθ_pos, hθ_le⟩ := capAngle_bounds hlo hhi
  let u : Euc 2 := (dist p q)⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    have hpos : 0 < dist p q := by linarith
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ (ne_of_gt hpos)]
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]; ring
    have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hu_norm, one_pow] at h2
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let α₀ : ℝ := Complex.arg z
  have hcos_α₀ : Real.cos α₀ = u 0 := by
    have h := Complex.cos_arg hz_ne
    rw [hz_norm, div_one] at h
    exact h
  have hsin_α₀ : Real.sin α₀ = u 1 := by
    have h := Complex.sin_arg z
    rw [hz_norm, div_one] at h
    exact h
  have hα₀_lo : -Real.pi < α₀ := Complex.neg_pi_lt_arg z
  have hα₀_hi : α₀ ≤ Real.pi := Complex.arg_le_pi z
  let α : ℝ := if 0 ≤ α₀ then α₀ else α₀ + 2 * Real.pi
  have hα_mem : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    dsimp [α]; split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · push Not at h; exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_α : Real.cos α = u 0 := by
    dsimp [α]; split_ifs <;> [exact hcos_α₀; rw [Real.cos_add_two_pi, hcos_α₀]]
  have hsin_α : Real.sin α = u 1 := by
    dsimp [α]; split_ifs <;> [exact hsin_α₀; rw [Real.sin_add_two_pi, hsin_α₀]]
  have hinner_eq : ∀ t : ℝ, @inner ℝ (Euc 2) _ (unitDir t) u = Real.cos (t - α) := by
    intro t
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [unitDir, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    rw [← hcos_α, ← hsin_α, Real.cos_sub]
    ring
  have hcos_gt : ∀ s : ℝ, s ∈ Set.Ioo (α - θ) (α + θ) → Real.cos θ < Real.cos (s - α) := by
    intro s hs
    have habs : |s - α| < θ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← Real.cos_abs (s - α)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩ habs
  let I : Set ℝ := Set.Ioo (α - θ) (α + θ)
  have hvol_I : volume I = ENNReal.ofReal (2 * θ) := by
    dsimp [I]; rw [Real.volume_Ioo]; ring_nf
  -- Split into three clean cases depending on whether I wraps around 0 or 2π.
  by_cases hlow : α - θ < 0
  · let A : Set ℝ := Set.Ico 0 (α + θ)
    let B : Set ℝ := Set.Ioo (α - θ + 2 * Real.pi) (2 * Real.pi)
    have hA_sub : A ⊆ capArc p q := by
      intro t ht
      refine ⟨⟨ht.1, by linarith [ht.2, hlow, hθ_le, Real.pi_pos]⟩, ?_⟩
      rw [hinner_eq]
      exact hcos_gt t ⟨by linarith [ht.1], ht.2⟩
    have hB_sub : B ⊆ capArc p q := by
      intro t ht
      refine ⟨⟨by linarith [ht.1, hα_mem.1, hθ_le, Real.pi_pos], ht.2⟩, ?_⟩
      rw [hinner_eq]
      have hper : Real.cos (t - α) = Real.cos ((t - 2 * Real.pi) - α) := by
        rw [show t - α = ((t - 2 * Real.pi) - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      rw [hper]
      exact hcos_gt (t - 2 * Real.pi) ⟨by linarith [ht.1], by linarith [ht.2, hα_mem.1]⟩
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro t htA htB
      linarith [htA.2, htB.1, Real.pi_pos]
    have hvol_sum : ENNReal.ofReal (2 * θ) = volume A + volume B := by
      rw [Real.volume_Ico, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith [hα_mem.1]) (by linarith)]
      congr 1; ring
    rw [hvol_sum, ← measure_union hdisj measurableSet_Ioo]
    exact measure_mono (Set.union_subset hA_sub hB_sub)
  · push Not at hlow
    by_cases hhigh : 2 * Real.pi < α + θ
    · let A : Set ℝ := Set.Ioo (α - θ) (2 * Real.pi)
      let B : Set ℝ := Set.Ico 0 (α + θ - 2 * Real.pi)
      have hA_sub : A ⊆ capArc p q := by
        intro t ht
        refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
        rw [hinner_eq]
        exact hcos_gt t ⟨ht.1, by linarith [ht.2]⟩
      have hB_sub : B ⊆ capArc p q := by
        intro t ht
        refine ⟨⟨ht.1, by linarith [ht.2, hα_mem.2, Real.pi_pos]⟩, ?_⟩
        rw [hinner_eq]
        have hper : Real.cos (t - α) = Real.cos ((t + 2 * Real.pi) - α) := by
          rw [show (t + 2 * Real.pi) - α = (t - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
        rw [hper]
        exact hcos_gt (t + 2 * Real.pi) ⟨by linarith [ht.1, hα_mem.2], by linarith [ht.2]⟩
      have hdisj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro t htA htB
        linarith [htA.1, htB.2, Real.pi_pos]
      have hvol_sum : ENNReal.ofReal (2 * θ) = volume A + volume B := by
        rw [Real.volume_Ioo, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith [hα_mem.2]) (by linarith)]
        congr 1; ring
      rw [hvol_sum, ← measure_union hdisj measurableSet_Ico]
      exact measure_mono (Set.union_subset hA_sub hB_sub)
    · push Not at hhigh
      have hI_sub : I ⊆ capArc p q := by
        intro t ht
        refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hinner_eq]
        exact hcos_gt t ht
      rw [← hvol_I]
      exact measure_mono hI_sub

/-- **Total Neighbor Angle Bound**: The half-angles `capAngle p q` of all neighbors `q` of `p`
sum to at most `π`. -/
theorem sum_capAngle_le_pi {S : Set (Euc 2)} (hS : IsPacking S) {p : Euc 2} (hp : p ∈ S)
    (N : Finset (Euc 2)) (hN : (N : Set (Euc 2)) ⊆ neighbors S p) :
    ∑ q ∈ N, capAngle p q ≤ Real.pi := by
  have hdisj : (N : Set (Euc 2)).PairwiseDisjoint (capArc p) := fun q₁ h₁ q₂ h₂ hne =>
    disjoint_capArc hS hp (hN h₁) (hN h₂) hne
  have hsub : (⋃ q ∈ (N : Set (Euc 2)), capArc p q) ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_coe] at ht
    rcases ht with ⟨q, _, hq⟩
    exact hq.1
  have hsum_le : ∑ q ∈ N, ENNReal.ofReal (2 * capAngle p q) ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc ∑ q ∈ N, ENNReal.ofReal (2 * capAngle p q)
        ≤ ∑ q ∈ N, volume (capArc p q) := Finset.sum_le_sum fun q hq => by
          have hmem := hN hq
          exact volume_capArc_ge (hS p hp q hmem.1 hmem.2.1.symm) hmem.2.2
      _ = volume (⋃ q ∈ N, capArc p q) :=
          (measure_biUnion_finset hdisj fun q _ => measurableSet_capArc p q).symm
      _ ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]
  have hnn : ∀ q ∈ N, 0 ≤ 2 * capAngle p q := fun q hq => by
    have hmem := hN hq
    have hpos := (capAngle_bounds (hS p hp q hmem.1 hmem.2.1.symm) hmem.2.2).1
    linarith
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hsum_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).mp hsum_le
  rw [← Finset.mul_sum] at hreal
  linarith

/-! ### Part 3: Exact Area of a Circular Cap via Rotation, Tonelli, and FTC -/

/-- Canonical circular cap `{ (x, y) | x² + y² < R² ∧ d ≤ x }` in `Euc 2`. -/
def stdCap (R d : ℝ) : Set (Euc 2) :=
  { x : Euc 2 | x 0 ^ 2 + x 1 ^ 2 < R ^ 2 ∧ d ≤ x 0 }

/-- 1D FTC evaluation: `∫ x in d..R, 2 * √(R² - x²) = R² * (θ - sin θ * cos θ)` where
`θ = arccos (d / R)`. -/
private theorem integral_two_sqrt_sub_sq {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∫ x in d..R, 2 * √(R ^ 2 - x ^ 2) =
      R ^ 2 * (Real.arccos (d / R) - Real.sin (Real.arccos (d / R)) * Real.cos (Real.arccos (d / R))) := by
  have hR : 0 < R := lt_trans hd hdR
  let F : ℝ → ℝ := fun x => x * √(R ^ 2 - x ^ 2) + R ^ 2 * Real.arcsin (x / R)
  have hF_cont : ContinuousOn F (Set.Icc d R) := by
    dsimp [F]
    fun_prop
  have hF_deriv : ∀ x ∈ Set.Ioo d R, HasDerivAt F (2 * √(R ^ 2 - x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hd hx.1
    have hrad_pos : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.2]
    have hrad_ne : R ^ 2 - x ^ 2 ≠ 0 := ne_of_gt hrad_pos
    have hsqrt_pos : 0 < √(R ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt_ne : √(R ^ 2 - x ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hsub_deriv : HasDerivAt (fun t : ℝ => R ^ 2 - t ^ 2) (-2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun t : ℝ => R ^ 2 - t ^ 2) (0 - 2 * x) x :=
        (hasDerivAt_const x (R ^ 2)).sub h1
      simpa using h2
    have hsqrt_deriv : HasDerivAt (fun t => √(R ^ 2 - t ^ 2)) ((-2 * x) / (2 * √(R ^ 2 - x ^ 2))) x := by
      have h := (Real.hasDerivAt_sqrt hrad_ne).comp x hsub_deriv
      have heq : 1 / (2 * √(R ^ 2 - x ^ 2)) * (-2 * x) = (-2 * x) / (2 * √(R ^ 2 - x ^ 2)) := by ring
      rwa [heq] at h
    have hterm1 : HasDerivAt (fun t => t * √(R ^ 2 - t ^ 2))
        (1 * √(R ^ 2 - x ^ 2) + x * ((-2 * x) / (2 * √(R ^ 2 - x ^ 2)))) x :=
      (hasDerivAt_id x).mul hsqrt_deriv
    have hdiv_lt1 : x / R < 1 := (div_lt_one hR).mpr hx.2
    have hdiv_gt : -1 < x / R := by
      have : 0 < x / R := div_pos hx_pos hR
      linarith
    have harcsin_deriv : HasDerivAt (fun t => Real.arcsin (t / R))
        ((1 / √(1 - (x / R) ^ 2)) * (1 / R)) x := by
      have hdiv : HasDerivAt (fun t => t / R) (1 / R) x := by
        simpa using (hasDerivAt_id x).div_const R
      exact (Real.hasDerivAt_arcsin (ne_of_gt hdiv_gt) (ne_of_lt hdiv_lt1)).comp x hdiv
    have hterm2 : HasDerivAt (fun t => R ^ 2 * Real.arcsin (t / R))
        (R ^ 2 * ((1 / √(1 - (x / R) ^ 2)) * (1 / R))) x :=
      harcsin_deriv.const_mul (R ^ 2)
    have htot := hterm1.add hterm2
    have hsqrt_rel : √(1 - (x / R) ^ 2) = √(R ^ 2 - x ^ 2) / R := by
      have h1 : 1 - (x / R) ^ 2 = (R ^ 2 - x ^ 2) / R ^ 2 := by
        have hR_ne : R ≠ 0 := ne_of_gt hR
        field_simp
      rw [h1, Real.sqrt_div (le_of_lt hrad_pos), Real.sqrt_sq (le_of_lt hR)]
    have hval_eq :
        1 * √(R ^ 2 - x ^ 2) + x * ((-2 * x) / (2 * √(R ^ 2 - x ^ 2))) +
          R ^ 2 * ((1 / √(1 - (x / R) ^ 2)) * (1 / R)) = 2 * √(R ^ 2 - x ^ 2) := by
      rw [hsqrt_rel]
      have hR_ne : R ≠ 0 := ne_of_gt hR
      have hsq : √(R ^ 2 - x ^ 2) * √(R ^ 2 - x ^ 2) = R ^ 2 - x ^ 2 :=
        Real.mul_self_sqrt (le_of_lt hrad_pos)
      field_simp
      nlinarith
    rwa [hval_eq] at htot
  have hint : IntervalIntegrable (fun x => 2 * √(R ^ 2 - x ^ 2)) volume d R := by
    refine ContinuousOn.intervalIntegrable ?_
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hdR) hF_cont hF_deriv hint]
  dsimp [F]
  rw [sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self (ne_of_gt hR), Real.arcsin_one]
  have hdR_mem : d / R ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by have : 0 < d / R := div_pos hd hR; linarith, le_of_lt ((div_lt_one hR).mpr hdR)⟩
  have hcos : Real.cos (Real.arccos (d / R)) = d / R := Real.cos_arccos hdR_mem.1 hdR_mem.2
  have hsin : Real.sin (Real.arccos (d / R)) = √(1 - (d / R) ^ 2) := Real.sin_arccos (d / R)
  have harc : Real.pi / 2 - Real.arcsin (d / R) = Real.arccos (d / R) :=
    (Real.arccos_eq_pi_div_two_sub_arcsin (d / R)).symm
  have hsqrt_rel : √(1 - (d / R) ^ 2) = √(R ^ 2 - d ^ 2) / R := by
    have hrad : 0 ≤ R ^ 2 - d ^ 2 := by nlinarith
    have h1 : 1 - (d / R) ^ 2 = (R ^ 2 - d ^ 2) / R ^ 2 := by
      have hR_ne : R ≠ 0 := ne_of_gt hR
      field_simp
    rw [h1, Real.sqrt_div hrad, Real.sqrt_sq (le_of_lt hR)]
  rw [hcos, hsin, hsqrt_rel, ← harc]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp
  ring

/-- Volume of the canonical circular cap `stdCap R d` in `Euc 2`. -/
theorem volume_stdCap {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    volume (stdCap R d) =
      ENNReal.ofReal (R ^ 2 * (Real.arccos (d / R) -
        Real.sin (Real.arccos (d / R)) * Real.cos (Real.arccos (d / R)))) := by
  have hR : 0 < R := lt_trans hd hdR
  let S_prod : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ d ≤ p.1 }
  have hS_meas : MeasurableSet S_prod := by
    have h1 : IsOpen { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 } :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsClosed { p : ℝ × ℝ | d ≤ p.1 } :=
      isClosed_le continuous_const continuous_fst
    exact h1.measurableSet.inter h2.measurableSet
  -- Relate volume (stdCap R d) on Euc 2 to volume S_prod on ℝ × ℝ.
  have hvol_eq : volume (stdCap R d) = volume S_prod := by
    have hmeas_std : MeasurableSet (stdCap R d) := by
      have h1 : IsOpen { x : Euc 2 | x 0 ^ 2 + x 1 ^ 2 < R ^ 2 } :=
        isOpen_lt (by
          have h0 : Continuous fun x : Euc 2 => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
          have h1 : Continuous fun x : Euc 2 => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
          fun_prop) continuous_const
      have h2 : IsClosed { x : Euc 2 | d ≤ x 0 } :=
        isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
      exact h1.measurableSet.inter h2.measurableSet
    have hvp1 := PiLp.volume_preserving_toLp (Fin 2)
    have hvp2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hpre1 : (WithLp.toLp 2 : (Fin 2 → ℝ) → Euc 2) ⁻¹' stdCap R d = e ⁻¹' S_prod := by
      ext f
      simp [stdCap, S_prod, e, MeasurableEquiv.finTwoArrow]
    rw [← hvp1.measure_preimage hmeas_std.nullMeasurableSet, hpre1,
      hvp2.measure_preimage hS_meas.nullMeasurableSet]
  rw [hvol_eq]
  -- Evaluate volume S_prod by Tonelli's theorem.
  rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S_prod) =
      (Set.Ico d R).indicator (fun t => ENNReal.ofReal (2 * √(R ^ 2 - t ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Set.Ico d R
    · rw [Set.indicator_of_mem hx]
      have hrad : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hset : Prod.mk x ⁻¹' S_prod = Set.Ioo (-√(R ^ 2 - x ^ 2)) (√(R ^ 2 - x ^ 2)) := by
        ext y
        simp only [Set.mem_preimage, S_prod, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨hlt, _⟩
          have hy2 : y ^ 2 < √(R ^ 2 - x ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hrad)]; linarith
          have habs : |y| < √(R ^ 2 - x ^ 2) := by
            nlinarith [abs_nonneg y, Real.sqrt_nonneg (R ^ 2 - x ^ 2), sq_abs y]
          exact abs_lt.mp habs
        · rintro ⟨h1, h2⟩
          refine ⟨?_, hx.1⟩
          have habs : |y| < √(R ^ 2 - x ^ 2) := abs_lt.mpr ⟨h1, h2⟩
          have hsq : y ^ 2 < √(R ^ 2 - x ^ 2) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg y, Real.sqrt_nonneg (R ^ 2 - x ^ 2)]
          rw [Real.sq_sqrt (le_of_lt hrad)] at hsq
          linarith
      rw [hset, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' S_prod = ∅ := by
        ext y
        simp only [Set.mem_preimage, S_prod, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hlt, hge⟩
        have hxR : x < R := by nlinarith [sq_nonneg y]
        exact hx ⟨hge, hxR⟩
      rw [hempty, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hint : IntegrableOn (fun t : ℝ => 2 * √(R ^ 2 - t ^ 2)) (Set.Ioc d R) volume := by
    refine ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc d R))] fun t : ℝ => 2 * √(R ^ 2 - t ^ 2) :=
    Filter.Eventually.of_forall fun t => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (le_of_lt hdR),
    integral_two_sqrt_sub_sq hd hdR]

/-- Rotation invariance: `volume (cap p q) = volume (stdCap R0 (dist p q / 2))`. -/
theorem volume_cap_eq {p q : Euc 2} (hlo : 2 ≤ dist p q) (hhi : dist p q < 2 * R0) :
    volume (cap p q) =
      ENNReal.ofReal (R0 ^ 2 * (capAngle p q - Real.sin (capAngle p q) * Real.cos (capAngle p q))) := by
  have hdist_pos : 0 < dist p q := by linarith
  let d : ℝ := dist p q / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_lt : d < R0 := by dsimp [d]; linarith
  let u : Euc 2 := (dist p q)⁻¹ • (q - p)
  have hu_norm_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdist_pos, ← dist_eq_norm, dist_comm q p,
        inv_mul_cancel₀ (ne_of_gt hdist_pos)]
    have h := EuclideanSpace.norm_sq_eq u
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
    rw [hu_norm, one_pow] at h
    exact h.symm
  let Rot : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have hdet_Rot : LinearMap.det Rot = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b Rot 0 0 = u 0 := by
      rw [LinearMap.toMatrix_apply]; simp [b, Rot, EuclideanSpace.basisFun_apply]
    have h01 : LinearMap.toMatrix b b Rot 0 1 = -u 1 := by
      rw [LinearMap.toMatrix_apply]; simp [b, Rot, EuclideanSpace.basisFun_apply]
    have h10 : LinearMap.toMatrix b b Rot 1 0 = u 1 := by
      rw [LinearMap.toMatrix_apply]; simp [b, Rot, EuclideanSpace.basisFun_apply]
    have h11 : LinearMap.toMatrix b b Rot 1 1 = u 0 := by
      rw [LinearMap.toMatrix_apply]; simp [b, Rot, EuclideanSpace.basisFun_apply]
    rw [h00, h01, h10, h11]
    linarith [hu_norm_sq]
  have hRot_norm_sq : ∀ y : Euc 2, ‖Rot y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Rot, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc (u 0 * y 0 - u 1 * y 1) ^ 2 + (u 1 * y 0 + u 0 * y 1) ^ 2
        = (u 0 ^ 2 + u 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by ring
      _ = y 0 ^ 2 + y 1 ^ 2 := by rw [hu_norm_sq, one_mul]
  have hRot_inner_u : ∀ y : Euc 2, @inner ℝ (Euc 2) _ (Rot y) u = y 0 := by
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Rot, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    calc u 0 * (u 0 * y 0 - u 1 * y 1) + u 1 * (u 1 * y 0 + u 0 * y 1)
        = (u 0 ^ 2 + u 1 ^ 2) * y 0 := by ring
      _ = y 0 := by rw [hu_norm_sq, one_mul]
  -- Inverse rotation RotInv for showing surjectivity onto cap p q.
  let RotInv : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have hRot_inv : ∀ z : Euc 2, Rot (RotInv z) = z := by
    intro z; ext i; fin_cases i
    · simp only [Rot, RotInv, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc u 0 * (u 0 * z 0 + u 1 * z 1) - u 1 * (-u 1 * z 0 + u 0 * z 1)
          = (u 0 ^ 2 + u 1 ^ 2) * z 0 := by ring
        _ = z 0 := by rw [hu_norm_sq, one_mul]
    · simp only [Rot, RotInv, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc u 1 * (u 0 * z 0 + u 1 * z 1) + u 0 * (-u 1 * z 0 + u 0 * z 1)
          = (u 0 ^ 2 + u 1 ^ 2) * z 1 := by ring
        _ = z 1 := by rw [hu_norm_sq, one_mul]
  have hcap_image : cap p q = (fun z => p + z) '' (Rot '' stdCap R0 d) := by
    ext x
    constructor
    · intro hx
      let z : Euc 2 := x - p
      let y : Euc 2 := RotInv z
      refine ⟨z, ⟨y, ?_, hRot_inv z⟩, by dsimp [z]; abel⟩
      have hRoty : Rot y = z := hRot_inv z
      have hz_lt : ‖z‖ < R0 := by simpa [z, dist_eq_norm] using hx.1
      have h1 : y 0 ^ 2 + y 1 ^ 2 < R0 ^ 2 := by
        rw [← hRot_norm_sq y, hRoty]
        nlinarith [norm_nonneg z, R0_pos]
      have h2 : d ≤ y 0 := by
        have hsq_le : dist x q ^ 2 ≤ dist x p ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hx.2 2
        have hxsub : x - q = z - (q - p) := by dsimp [z]; abel
        rw [dist_eq_norm, dist_eq_norm, hxsub, norm_sub_sq_real] at hsq_le
        have hqp_norm : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
        have hqp_eq : q - p = dist p q • u := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hdist_pos), one_smul]
        have hinner : @inner ℝ (Euc 2) _ z (q - p) = dist p q * y 0 := by
          rw [hqp_eq, inner_smul_right, ← hRoty, hRot_inner_u]
        have hzp : ‖x - p‖ = ‖z‖ := rfl
        rw [hqp_norm, hzp, hinner] at hsq_le
        dsimp [d]
        nlinarith
      exact ⟨h1, h2⟩
    · rintro ⟨_, ⟨y, ⟨hy1, hy2⟩, rfl⟩, rfl⟩
      have hdist_p : dist (p + Rot y) p = ‖Rot y‖ := by
        rw [dist_eq_norm]; simp
      have hlt : dist (p + Rot y) p < R0 := by
        rw [hdist_p]
        have : ‖Rot y‖ ^ 2 < R0 ^ 2 := by rw [hRot_norm_sq]; exact hy1
        nlinarith [norm_nonneg (Rot y), R0_pos]
      have hle : dist (p + Rot y) q ≤ dist (p + Rot y) p := by
        have hsq : dist (p + Rot y) q ^ 2 ≤ dist (p + Rot y) p ^ 2 := by
          rw [hdist_p, dist_eq_norm]
          have hsub : p + Rot y - q = Rot y - (q - p) := by abel
          rw [hsub, norm_sub_sq_real]
          have hqp_norm : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
          have hqp_eq : q - p = dist p q • u := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hdist_pos), one_smul]
          have hinner : @inner ℝ (Euc 2) _ (Rot y) (q - p) = dist p q * y 0 := by
            rw [hqp_eq, inner_smul_right, hRot_inner_u]
          rw [hqp_norm, hinner]
          dsimp [d] at hy2
          nlinarith
        nlinarith [dist_nonneg (x := p + Rot y) (y := q), dist_nonneg (x := p + Rot y) (y := p)]
      exact ⟨hlt, hle⟩
  rw [hcap_image, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap volume Rot (stdCap R0 d), hdet_Rot, abs_one, ENNReal.ofReal_one,
    one_mul, volume_stdCap hd_pos hd_lt]
  have hd_div : d / R0 = dist p q / (2 * R0) := by dsimp [d]; ring
  rw [hd_div]
  rfl

/-! ### Part 4: Concavity of Sine and the Truncated Voronoi Area Lower Bound `≥ 2√3` -/

/-- Concavity of `Real.sin` on `[0, π]`. -/
private theorem concaveOn_sin_Icc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi)
    Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn ?_ ?_
  · rw [Real.deriv_sin]
    exact Real.differentiable_cos.differentiableOn
  · intro x hx
    rw [interior_Icc] at hx
    change deriv (deriv Real.sin) x ≤ 0
    rw [Real.deriv_sin, Real.deriv_cos]
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx.1) (le_of_lt hx.2)
    linarith

/-- Key 1-variable inequality: for `θ ∈ [0, π / 6]`,
`θ - sin θ * cos θ ≤ (θ / (π / 6)) * (π / 6 - √3 / 4)`. -/
private theorem capArea_ratio_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 6) :
    θ - Real.sin θ * Real.cos θ ≤ (θ / (Real.pi / 6)) * (Real.pi / 6 - √3 / 4) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let t : ℝ := θ / (Real.pi / 6)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; exact (div_le_one (by positivity)).mpr h1
  have h1t : 0 ≤ 1 - t := by linarith
  have hconv : (1 - t) • (0 : ℝ) + t • (Real.pi / 3) = 2 * θ := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    dsimp [t]
    field_simp
    ring
  have hineq := concaveOn_sin_Icc.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, le_of_lt hpi_pos⟩)
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith⟩)
    h1t ht0 (by ring)
  rw [hconv] at hineq
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_three] at hineq
  have hdouble : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [hdouble] at hineq
  have hθ_eq : θ = t * (Real.pi / 6) := by
    dsimp [t]; field_simp
  change θ - Real.sin θ * Real.cos θ ≤ t * (Real.pi / 6 - √3 / 4)
  linarith

/-- **Fejes Tóth's Truncated Voronoi Area Bound**: Every center `p ∈ S` of an arbitrary 2D
unit-disk packing has truncated Voronoi cell of area at least `2 * √3`. -/
theorem volume_truncVoronoi_ge {S : Set (Euc 2)} (hS : IsPacking S) {p : Euc 2} (hp : p ∈ S) :
    2 * √3 ≤ (volume (truncVoronoi S p)).toReal := by
  let N : Finset (Euc 2) := (neighbors_finite hS p).toFinset
  have hN_sub : (N : Set (Euc 2)) ⊆ neighbors S p := fun q hq =>
    (neighbors_finite hS p).mem_toFinset.mp hq
  have hsum_θ : ∑ q ∈ N, capAngle p q ≤ Real.pi := sum_capAngle_le_pi hS hp N hN_sub
  -- Upper bound on sum of cap areas.
  have hcap_le : ∀ q ∈ N,
      (volume (cap p q)).toReal ≤ R0 ^ 2 * ((capAngle p q / (Real.pi / 6)) * (Real.pi / 6 - √3 / 4)) := by
    intro q hq
    have hmem := hN_sub hq
    have hlo : 2 ≤ dist p q := hS p hp q hmem.1 hmem.2.1.symm
    have hhi : dist p q < 2 * R0 := hmem.2.2
    rw [volume_cap_eq hlo hhi]
    obtain ⟨hθ_pos, hθ_le⟩ := capAngle_bounds hlo hhi
    have hratio := capArea_ratio_le (le_of_lt hθ_pos) hθ_le
    have hcap_nn : 0 ≤ R0 ^ 2 * (capAngle p q - Real.sin (capAngle p q) * Real.cos (capAngle p q)) := by
      have hsc : Real.sin (capAngle p q) * Real.cos (capAngle p q) ≤ capAngle p q := by
        have hsin_le : Real.sin (2 * capAngle p q) ≤ 2 * capAngle p q :=
          Real.sin_le (by linarith)
        rw [Real.sin_two_mul] at hsin_le
        linarith
      exact mul_nonneg (sq_nonneg R0) (by linarith)
    rw [ENNReal.toReal_ofReal hcap_nn]
    exact mul_le_mul_of_nonneg_left hratio (sq_nonneg R0)
  have hsum_cap : (∑ q ∈ N, (volume (cap p q)).toReal) ≤ Real.pi * R0 ^ 2 - 2 * √3 := by
    have hconst_nn : 0 ≤ Real.pi / 6 - √3 / 4 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqrt3 : √3 < 2 := by
        have : √3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      linarith
    calc ∑ q ∈ N, (volume (cap p q)).toReal
        ≤ ∑ q ∈ N, R0 ^ 2 * ((capAngle p q / (Real.pi / 6)) * (Real.pi / 6 - √3 / 4)) :=
          Finset.sum_le_sum hcap_le
      _ = (R0 ^ 2 * ((Real.pi / 6 - √3 / 4) / (Real.pi / 6))) * (∑ q ∈ N, capAngle p q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (R0 ^ 2 * ((Real.pi / 6 - √3 / 4) / (Real.pi / 6))) * Real.pi :=
          mul_le_mul_of_nonneg_left hsum_θ (by positivity)
      _ = Real.pi * R0 ^ 2 - 2 * √3 := by
          rw [R0_sq]
          have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          field_simp
          ring
  -- Ball B(p, R0) ⊆ truncVoronoi S p ∪ ⋃ q ∈ N, cap p q.
  have hcover : Metric.ball p R0 ⊆ truncVoronoi S p ∪ ⋃ q ∈ (N : Set (Euc 2)), cap p q := by
    intro x hx
    by_cases hmem : x ∈ ⋃ q ∈ (N : Set (Euc 2)), cap p q
    · exact Or.inr hmem
    · left
      rw [truncVoronoi_eq_ball_sdiff]
      refine ⟨hx, fun h => hmem ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_coe] at h ⊢
      rcases h with ⟨q, hq, hxq⟩
      exact ⟨q, (neighbors_finite hS p).mem_toFinset.mpr hq, hxq⟩
  have hmeas_le : volume (Metric.ball p R0) ≤
      volume (truncVoronoi S p) + ∑ q ∈ N, volume (cap p q) := by
    calc volume (Metric.ball p R0)
        ≤ volume (truncVoronoi S p ∪ ⋃ q ∈ (N : Set (Euc 2)), cap p q) := measure_mono hcover
      _ ≤ volume (truncVoronoi S p) + volume (⋃ q ∈ N, cap p q) := measure_union_le _ _
      _ ≤ volume (truncVoronoi S p) + ∑ q ∈ N, volume (cap p q) := by
          gcongr
          exact measure_biUnion_finset_le _ _
  have hfin_vor : volume (truncVoronoi S p) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (truncVoronoi_subset_ball S p)) measure_ball_lt_top)
  have hfin_cap : ∀ q ∈ N, volume (cap p q) ≠ ⊤ := fun q _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun _ hx => hx.1) measure_ball_lt_top)
  have hfin_sum : (∑ q ∈ N, volume (cap p q)) ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun q hq => lt_top_iff_ne_top.mpr (hfin_cap q hq))
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_vor, hfin_sum⟩) hmeas_le
  rw [ENNReal.toReal_add hfin_vor hfin_sum, ENNReal.toReal_sum hfin_cap,
    volume_ball_euc2 p (le_of_lt R0_pos), ENNReal.toReal_ofReal (by positivity)] at htr
  linarith

/-! ### Part 5: Thue's 2D General (Non-Lattice) Kepler Theorem -/

/-- **Explicit Finite-Radius Bound for Any 2D Unit-Disk Packing**:
For EVERY unit-disk packing `S ⊆ ℝ²` (arbitrary, not necessarily lattice or periodic) and EVERY
radius `R > 0`,
`packingDensityAt 2 S R ≤ (π / √12) * ((R + 1 + 2 / √3) / R) ^ 2`. -/
theorem thue_2d_finite_radius_bound {S : Set (Euc 2)} (hS : IsPacking S) {R : ℝ} (hR : 0 < R) :
    packingDensityAt 2 S R ≤ (Real.pi / √12) * ((R + 1 + R0) / R) ^ 2 := by
  let P_fin := hS.finite_inter_ball (by omega) (R + 1)
  let P : Finset (Euc 2) := P_fin.toFinset
  have hP_mem : ∀ p, p ∈ P ↔ p ∈ S ∧ p ∈ Metric.ball (0 : Euc 2) (R + 1) :=
    fun p => P_fin.mem_toFinset
  -- Step 1: Every ball in covered S meeting ball 0 R has center in P.
  have hcov_sub : covered S ∩ Metric.ball (0 : Euc 2) R ⊆ ⋃ p ∈ (P : Set (Euc 2)), Metric.ball p 1 := by
    rintro x ⟨hx_cov, hx_R⟩
    simp only [covered, Set.mem_iUnion] at hx_cov
    rcases hx_cov with ⟨p, hpS, hxp⟩
    simp only [Set.mem_iUnion, Finset.mem_coe]
    refine ⟨p, (hP_mem p).mpr ⟨hpS, ?_⟩, hxp⟩
    rw [Metric.mem_ball] at hxp hx_R ⊢
    have htri : dist p 0 ≤ dist p x + dist x 0 := dist_triangle p x 0
    rw [dist_comm p x] at htri
    linarith
  have hvol_cov : (volume (covered S ∩ Metric.ball (0 : Euc 2) R)).toReal ≤ (P.card : ℝ) * Real.pi := by
    have h1 : volume (covered S ∩ Metric.ball (0 : Euc 2) R) ≤
        ∑ p ∈ P, volume (Metric.ball p 1) :=
      le_trans (measure_mono hcov_sub) (measure_biUnion_finset_le _ _)
    have h2 : ∑ p ∈ P, volume (Metric.ball p 1) = (P.card : ENNReal) * ENNReal.ofReal Real.pi := by
      have hball : ∀ p : Euc 2, volume (Metric.ball p 1) = ENNReal.ofReal Real.pi := fun p => by
        rw [volume_ball_euc2 p zero_le_one, one_pow, mul_one]
      rw [Finset.sum_congr rfl fun p _ => hball p, Finset.sum_const, nsmul_eq_mul]
    rw [h2] at h1
    have hfin : (P.card : ENNReal) * ENNReal.ofReal Real.pi ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have htr := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (le_of_lt Real.pi_pos)] at htr
    exact htr
  -- Step 2: Disjoint truncated Voronoi cells for p ∈ P all lie inside ball 0 (R + 1 + R0).
  have hvor_sub : (⋃ p ∈ (P : Set (Euc 2)), truncVoronoi S p) ⊆
      Metric.ball (0 : Euc 2) (R + 1 + R0) := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    rcases hx with ⟨p, hpP, hxv⟩
    have hpR : dist p 0 < R + 1 := ((hP_mem p).mp hpP).2
    have hxp : dist x p < R0 := hxv.1
    rw [Metric.mem_ball]
    have htri : dist x 0 ≤ dist x p + dist p 0 := dist_triangle x p 0
    linarith
  have hdisj : (P : Set (Euc 2)).PairwiseDisjoint (truncVoronoi S) :=
    (truncVoronoi_pairwiseDisjoint S).subset fun p hp => ((hP_mem p).mp hp).1
  have hcard_bound : (P.card : ℝ) * (2 * √3) ≤ Real.pi * (R + 1 + R0) ^ 2 := by
    have h1 : ∑ p ∈ P, volume (truncVoronoi S p) ≤ volume (Metric.ball (0 : Euc 2) (R + 1 + R0)) := by
      rw [← measure_biUnion_finset hdisj fun p _ => measurableSet_truncVoronoi hS p]
      exact measure_mono hvor_sub
    have htr := ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) h1
    have hfin_vor : ∀ p ∈ P, volume (truncVoronoi S p) ≠ ⊤ := fun p _ =>
      ne_of_lt (lt_of_le_of_lt (measure_mono (truncVoronoi_subset_ball S p)) measure_ball_lt_top)
    rw [ENNReal.toReal_sum hfin_vor,
      volume_ball_euc2 0 (by linarith [R0_pos]), ENNReal.toReal_ofReal (by positivity)] at htr
    have hsum_ge : (P.card : ℝ) * (2 * √3) ≤ ∑ p ∈ P, (volume (truncVoronoi S p)).toReal := by
      calc (P.card : ℝ) * (2 * √3) = ∑ _p ∈ P, (2 * √3) := by simp
        _ ≤ ∑ p ∈ P, (volume (truncVoronoi S p)).toReal :=
            Finset.sum_le_sum fun p hp => volume_truncVoronoi_ge hS ((hP_mem p).mp hp).1
    linarith
  -- Step 3: Divide by volume (ball 0 R) = π * R².
  have hvolR : (volume (Metric.ball (0 : Euc 2) R)).toReal = Real.pi * R ^ 2 := by
    rw [volume_ball_euc2 0 (le_of_lt hR), ENNReal.toReal_ofReal (by positivity)]
  have hvolR_pos : 0 < Real.pi * R ^ 2 := by positivity
  have h12 : √12 = 2 * √3 := by
    have : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h23_pos : 0 < 2 * √3 := by positivity
  have hcard_le : (P.card : ℝ) ≤ Real.pi * (R + 1 + R0) ^ 2 / (2 * √3) :=
    (le_div_iff₀ h23_pos).mpr hcard_bound
  unfold packingDensityAt
  rw [hvolR, div_le_iff₀ hvolR_pos]
  calc (volume (covered S ∩ Metric.ball (0 : Euc 2) R)).toReal
      ≤ (P.card : ℝ) * Real.pi := hvol_cov
    _ ≤ (Real.pi * (R + 1 + R0) ^ 2 / (2 * √3)) * Real.pi :=
        mul_le_mul_of_nonneg_right hcard_le (le_of_lt Real.pi_pos)
    _ = (Real.pi / √12) * ((R + 1 + R0) / R) ^ 2 * (Real.pi * R ^ 2) := by
        rw [h12, div_pow]
        have hR_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hR)
        calc (Real.pi * (R + 1 + R0) ^ 2 / (2 * √3)) * Real.pi
            = (Real.pi / (2 * √3)) * (R + 1 + R0) ^ 2 * 1 * Real.pi := by ring
          _ = (Real.pi / (2 * √3)) * (R + 1 + R0) ^ 2 * (R ^ 2 / R ^ 2) * Real.pi := by
              rw [div_self hR_ne]
          _ = (Real.pi / (2 * √3)) * ((R + 1 + R0) ^ 2 / R ^ 2) * (Real.pi * R ^ 2) := by ring

/-- **Thue's Theorem (2D General Non-Lattice Kepler Conjecture, 1892 / Fejes Tóth 1940)**:
Every unit-disk packing `S ⊆ ℝ²` (arbitrary, without any lattice or periodicity assumption)
has asymptotic upper packing density at most `π / √12` (`≈ 0.90690`). -/
theorem thue_2d_kepler {S : Set (Euc 2)} (hS : IsPacking S) :
    upperDensity 2 S ≤ Real.pi / √12 := by
  let B : ℝ := 1 + R0
  have htend : Filter.Tendsto (fun R : ℝ => (Real.pi / √12) * ((R + B) / R) ^ 2)
      Filter.atTop (nhds (Real.pi / √12)) := by
    have hinv : Filter.Tendsto (fun R : ℝ => B / R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hadd : Filter.Tendsto (fun R : ℝ => 1 + B / R) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hpow : Filter.Tendsto (fun R : ℝ => (Real.pi / √12) * (1 + B / R) ^ 2)
        Filter.atTop (nhds (Real.pi / √12)) := by
      simpa using tendsto_const_nhds.mul (hadd.pow 2)
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    congr 2
    field_simp
  refine upperDensity_le_of_eventually_le ?_ htend
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  simpa [B, add_assoc] using thue_2d_finite_radius_bound hS hR

end

end Kepler

