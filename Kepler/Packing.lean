module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Sphere Packings, Ball Volumes, and Periodic Packing Density

This module defines unit-sphere packings in `EuclideanSpace ℝ (Fin n)`, their finite-radius and
asymptotic upper packing densities, explicit ball volume formulas in dimensions 2 and 3, and a
general convergence theorem computing the exact asymptotic density of any lattice or periodic
sphere packing in `ℝ^n`.
-/

@[expose] public section

namespace Kepler

open MeasureTheory Filter Topology

noncomputable section

/-- `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A set of centers `S ⊆ ℝ^n` is a unit-sphere packing if distinct centers are at distance `≥ 2`
(equivalently, open unit balls centered at points of `S` are pairwise disjoint). -/
def IsPacking {n : ℕ} (S : Set (Euc n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 ≤ dist x y

/-- The region covered by the open unit balls centered at `S`. -/
def covered {n : ℕ} (S : Set (Euc n)) : Set (Euc n) :=
  ⋃ p ∈ S, Metric.ball p 1

/-- Fraction of `Metric.ball 0 R` covered by the unit balls centered at `S`. -/
def packingDensityAt (n : ℕ) (S : Set (Euc n)) (R : ℝ) : ℝ :=
  (volume (covered S ∩ Metric.ball (0 : Euc n) R)).toReal /
    (volume (Metric.ball (0 : Euc n) R)).toReal

/-- Asymptotic upper packing density `limsup_{R → ∞} packingDensityAt n S R`. -/
def upperDensity (n : ℕ) (S : Set (Euc n)) : ℝ :=
  Filter.limsup (packingDensityAt n S) Filter.atTop

/-! ### Part 1: Ball Volumes in `Euc n`, `Euc 2`, and `Euc 3` -/

theorem volume_ball_euc_eq {n : ℕ} (hn : 1 ≤ n) (x : Euc n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Euc n) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  have h := Measure.addHaar_ball (volume : Measure (Euc n)) x hr
  simpa [finrank_euclideanSpace_fin] using h

theorem volume_ball_euc2 (x : Euc 2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  rw [hgam, div_one, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm]

theorem volume_ball_euc3 (x : Euc 3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * r ^ 3) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num]
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hconst : √Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [hgam]
    have hsq : √Real.pi ^ 3 = Real.pi * √Real.pi := by
      rw [pow_succ, Real.sq_sqrt (le_of_lt Real.pi_pos)]
    rw [hsq]
    have hne : √Real.pi ≠ 0 := ne_of_gt hsqrt_pos
    field_simp
  rw [hconst, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3), mul_comm]

theorem volume_unitBall_pos {n : ℕ} :
    0 < (volume (Metric.ball (0 : Euc n) 1)).toReal := by
  have hpos : (0 : ENNReal) < volume (Metric.ball (0 : Euc n) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hne_top : volume (Metric.ball (0 : Euc n) 1) ≠ ⊤ :=
    ne_of_lt measure_ball_lt_top
  exact ENNReal.toReal_pos (ne_of_gt hpos) hne_top

theorem volume_ball_toReal_eq {n : ℕ} (hn : 1 ≤ n) (x : Euc n) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal = r ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal := by
  rw [volume_ball_euc_eq hn x hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr n)]

theorem volume_unitBall_euc2_toReal :
    (volume (Metric.ball (0 : Euc 2) 1)).toReal = Real.pi := by
  rw [volume_ball_euc2 0 zero_le_one]
  simp [le_of_lt Real.pi_pos]

theorem volume_unitBall_euc3_toReal :
    (volume (Metric.ball (0 : Euc 3) 1)).toReal = (4 / 3 : ℝ) * Real.pi := by
  rw [volume_ball_euc3 0 zero_le_one]
  have hnn : (0 : ℝ) ≤ (4 / 3 : ℝ) * Real.pi := by positivity
  simpa using ENNReal.toReal_ofReal hnn

/-! ### Part 2: Disjointness, Measurability, and Local Finiteness of Packings -/

theorem isOpen_covered {n : ℕ} (S : Set (Euc n)) : IsOpen (covered S) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

theorem measurableSet_covered {n : ℕ} (S : Set (Euc n)) : MeasurableSet (covered S) :=
  (isOpen_covered S).measurableSet

theorem IsPacking.pairwiseDisjoint_balls {n : ℕ} {S : Set (Euc n)} (hS : IsPacking S) :
    S.PairwiseDisjoint fun p => Metric.ball p 1 := by
  intro p hp q hq hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxp hxq
  rw [Metric.mem_ball] at hxp hxq
  have hdist := hS p hp q hq hne
  have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
  rw [dist_comm p x] at htri
  linarith

theorem IsPacking.finite_inter_ball {n : ℕ} (hn : 1 ≤ n) {S : Set (Euc n)}
    (hS : IsPacking S) (R : ℝ) : (S ∩ Metric.ball (0 : Euc n) R).Finite := by
  by_contra hinf
  have hInf : (S ∩ Metric.ball (0 : Euc n) R).Infinite := hinf
  let R' : ℝ := max R 0 + 1
  have hR'_nonneg : 0 ≤ R' := by dsimp [R']; positivity
  let v1 : ℝ := (volume (Metric.ball (0 : Euc n) 1)).toReal
  have hv1_pos : 0 < v1 := volume_unitBall_pos
  let vR : ℝ := (volume (Metric.ball (0 : Euc n) R')).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (vR / v1)
  obtain ⟨F, hF_sub, hF_card⟩ := hInf.exists_subset_card_eq N
  have hsub_union : (⋃ p ∈ (F : Set (Euc n)), Metric.ball p 1) ⊆ Metric.ball (0 : Euc n) R' := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    rcases hx with ⟨p, hpF, hxp⟩
    have hp := hF_sub hpF
    rw [Metric.mem_ball] at hxp ⊢
    have hpR : dist p 0 < R := hp.2
    have htri : dist x 0 ≤ dist x p + dist p 0 := dist_triangle x p 0
    have hmax : R ≤ max R 0 := le_max_left R 0
    dsimp [R']
    linarith
  have hdisj : (F : Set (Euc n)).PairwiseDisjoint fun p => Metric.ball p 1 :=
    hS.pairwiseDisjoint_balls.subset fun p hp => (hF_sub hp).1
  have hvol_le : ∑ p ∈ F, volume (Metric.ball p 1) ≤ volume (Metric.ball (0 : Euc n) R') := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub_union
  have hvol_eq : ∑ p ∈ F, volume (Metric.ball p 1) = (F.card : ENNReal) * volume (Metric.ball (0 : Euc n) 1) := by
    have hconst : ∀ p ∈ F, volume (Metric.ball p 1) = volume (Metric.ball (0 : Euc n) 1) := fun p _ => by
      rw [volume_ball_euc_eq hn p zero_le_one, one_pow, ENNReal.ofReal_one, one_mul]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hvol_eq, hF_card] at hvol_le
  have htoReal := ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  have hN_le : (N : ℝ) ≤ vR / v1 := (le_div_iff₀ hv1_pos).mpr htoReal
  linarith

theorem IsPacking.finite_inter_closedBall {n : ℕ} (hn : 1 ≤ n) {S : Set (Euc n)}
    (hS : IsPacking S) (R : ℝ) : (S ∩ Metric.closedBall (0 : Euc n) R).Finite :=
  (hS.finite_inter_ball hn (R + 1)).subset fun _ hx =>
    ⟨hx.1, Metric.closedBall_subset_ball (by linarith) hx.2⟩

theorem packingDensityAt_nonneg (n : ℕ) (S : Set (Euc n)) (R : ℝ) :
    0 ≤ packingDensityAt n S R :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem packingDensityAt_le_one (n : ℕ) (S : Set (Euc n)) {R : ℝ} :
    packingDensityAt n S R ≤ 1 := by
  unfold packingDensityAt
  by_cases h0 : (volume (Metric.ball (0 : Euc n) R)).toReal = 0
  · rw [h0, div_zero]; exact zero_le_one
  · have hpos : 0 < (volume (Metric.ball (0 : Euc n) R)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top)
      (measure_mono Set.inter_subset_right)

theorem upperDensity_eq_of_tendsto {n : ℕ} {S : Set (Euc n)} {d : ℝ}
    (h : Filter.Tendsto (packingDensityAt n S) Filter.atTop (nhds d)) :
    upperDensity n S = d :=
  h.limsup_eq

theorem upperDensity_le_of_eventually_le {n : ℕ} {S : Set (Euc n)} {u : ℝ → ℝ} {d : ℝ}
    (hle : ∀ᶠ R in Filter.atTop, packingDensityAt n S R ≤ u R)
    (htend : Filter.Tendsto u Filter.atTop (nhds d)) :
    upperDensity n S ≤ d := by
  unfold upperDensity
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (packingDensityAt n S) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨R, hR⟩ := ha.exists
    exact le_trans (packingDensityAt_nonneg n S R) hR
  have hbd_u : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    htend.isBoundedUnder_le
  calc Filter.limsup (packingDensityAt n S) Filter.atTop
      ≤ Filter.limsup u Filter.atTop := Filter.limsup_le_limsup hle hcob hbd_u
    _ = d := htend.limsup_eq

/-! ### Part 3: Unit Cube Volume and General Periodic / Lattice Density Theorem -/

/-- The half-open unit cube `[0, 1)^n` in `Euc n`. -/
def unitHalfOpenCube (n : ℕ) : Set (Euc n) :=
  { x : Euc n | ∀ i : Fin n, x i ∈ Set.Ico (0 : ℝ) 1 }

/-- Integer vector `z : Fin n → ℤ` embedded into `Euc n`. -/
def intVec (n : ℕ) (z : Fin n → ℤ) : Euc n :=
  WithLp.toLp 2 fun i => (z i : ℝ)

theorem intVec_apply (n : ℕ) (z : Fin n → ℤ) (i : Fin n) : intVec n z i = (z i : ℝ) := rfl

theorem intVec_zero (n : ℕ) : intVec n 0 = 0 := by
  ext i; simp [intVec]

theorem intVec_add (n : ℕ) (z₁ z₂ : Fin n → ℤ) :
    intVec n (z₁ + z₂) = intVec n z₁ + intVec n z₂ := by
  ext i; simp [intVec]

theorem intVec_sub (n : ℕ) (z₁ z₂ : Fin n → ℤ) :
    intVec n (z₁ - z₂) = intVec n z₁ - intVec n z₂ := by
  ext i; simp [intVec]

theorem intVec_neg (n : ℕ) (z : Fin n → ℤ) :
    intVec n (-z) = -intVec n z := by
  ext i; simp [intVec]

theorem intVec_injective (n : ℕ) : Function.Injective (intVec n) := by
  intro z₁ z₂ h
  funext i
  have hi : (intVec n z₁) i = (intVec n z₂) i := congrArg (fun v => v i) h
  simpa [intVec] using hi

theorem volume_unitHalfOpenCube (n : ℕ) : volume (unitHalfOpenCube n) = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → Euc n) ⁻¹' unitHalfOpenCube n =
      Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 := by
    ext x
    simp [unitHalfOpenCube]
  have hmeas : MeasurableSet (unitHalfOpenCube n) := by
    have h1 : unitHalfOpenCube n = ⋂ i : Fin n, { x : Euc n | x i ∈ Set.Ico (0 : ℝ) 1 } := by
      ext x; simp [unitHalfOpenCube]
    rw [h1]
    refine MeasurableSet.iInter fun i => measurableSet_Ico.preimage ?_
    exact (EuclideanSpace.proj i).continuous.measurable
  have hvp := PiLp.volume_preserving_toLp (Fin n)
  rw [← hvp.measure_preimage hmeas.nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

/-- The full-rank lattice `T(ℤ^n)` generated by a linear map `T : Euc n →ₗ[ℝ] Euc n`. -/
def latticeSet {n : ℕ} (T : Euc n →ₗ[ℝ] Euc n) : Set (Euc n) :=
  Set.range fun z : Fin n → ℤ => T (intVec n z)

/-- A periodic set `⋃ c ∈ C, (latticeSet T + c)` with lattice generator `T` and finite cell offsets
`C`. -/
def periodicSet {n : ℕ} (T : Euc n →ₗ[ℝ] Euc n) (C : Finset (Euc n)) : Set (Euc n) :=
  ⋃ c ∈ C, (fun p => p + c) '' latticeSet T

theorem latticeSet_eq_periodicSet_singleton {n : ℕ} (T : Euc n →ₗ[ℝ] Euc n) :
    latticeSet T = periodicSet T {0} := by
  ext x
  simp [periodicSet, latticeSet]

/-- **Master Periodic Packing Density Theorem**: For any dimension `n ≥ 1`, invertible linear map
`T : Euc n →ₗ[ℝ] Euc n`, and finite offset set `C` whose cosets modulo `latticeSet T` are distinct,
if `periodicSet T C` is a unit-sphere packing then its finite-radius density converges to
`|C| * volume(B_n(0, 1)) / |det T|`. -/
theorem tendsto_packingDensityAt_periodic {n : ℕ} (hn : 1 ≤ n)
    (T : Euc n →ₗ[ℝ] Euc n) (hdet : LinearMap.det T ≠ 0)
    (C : Finset (Euc n))
    (hcoset : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ - c₂ ∈ latticeSet T → c₁ = c₂)
    (hpack : IsPacking (periodicSet T C)) :
    Filter.Tendsto (packingDensityAt n (periodicSet T C)) Filter.atTop
      (nhds ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|)) := by
  by_cases hC_empty : C = ∅
  · subst hC_empty
    have hempty : periodicSet T ∅ = ∅ := by simp [periodicSet]
    have hzero : packingDensityAt n (periodicSet T ∅) = fun _ => 0 := by
      funext R
      simp [packingDensityAt, covered, hempty]
    rw [hzero]
    simp
  · have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_empty
    obtain ⟨c₀, hc₀⟩ := hC_ne
    have hT_unit : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hT_bij : Function.Bijective T := by
      rcases hT_unit with ⟨u, hu⟩
      have hleft : Function.LeftInverse u.inv T := fun x => by
        have h := congrArg (fun f : Euc n →ₗ[ℝ] Euc n => f x) u.inv_val
        simpa [hu] using h
      have hright : Function.RightInverse u.inv T := fun x => by
        have h := congrArg (fun f : Euc n →ₗ[ℝ] Euc n => f x) u.val_inv
        simpa [hu] using h
      exact ⟨hleft.injective, hright.surjective⟩
    have hT_inj : Function.Injective T := hT_bij.1
    let eT : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.ofBijective T hT_bij
    -- Fundamental parallelepiped F = T '' unitHalfOpenCube n.
    let F : Set (Euc n) := T '' unitHalfOpenCube n
    have hvol_F : volume F = ENNReal.ofReal |LinearMap.det T| := by
      dsimp [F]
      rw [Measure.addHaar_image_linearMap volume T (unitHalfOpenCube n),
        volume_unitHalfOpenCube n, mul_one]
    have hF_meas : MeasurableSet F := by
      have hcube_meas : MeasurableSet (unitHalfOpenCube n) := by
        have h1 : unitHalfOpenCube n = ⋂ i : Fin n, { x : Euc n | x i ∈ Set.Ico (0 : ℝ) 1 } := by
          ext x; simp [unitHalfOpenCube]
        rw [h1]
        exact MeasurableSet.iInter fun i =>
          measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
      let hhe : Homeomorph (Euc n) (Euc n) := eT.toContinuousLinearEquiv.toHomeomorph
      have hF_eq : F = hhe '' unitHalfOpenCube n := by
        ext y; simp [F, hhe, eT]
      rw [hF_eq]
      exact hhe.measurableEmbedding.measurableSet_image.mpr hcube_meas
    -- Pairwise disjointness of integer translates of F.
    have hF_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n → ℤ))
        fun z => (fun x => T (intVec n z) + x) '' F := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, heq⟩
      have hsum : T (intVec n z₁ + u₁) = T (intVec n z₂ + u₂) := by
        simpa [map_add] using heq.symm
      have hin := hT_inj hsum
      apply hne
      funext i
      have hi : (z₁ i : ℝ) + u₁ i = (z₂ i : ℝ) + u₂ i := by
        have := congrArg (fun v : Euc n => v i) hin
        simpa [intVec] using this
      have h1 := hu₁ i
      have h2 := hu₂ i
      have hdiff : |(z₁ i : ℝ) - (z₂ i : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hlt : |(z₁ i - z₂ i : ℤ)| < 1 := by exact_mod_cast hdiff
      have hlt2 := abs_lt.mp hlt
      omega
    -- Diameter bounds for F and C.
    let D_F : ℝ := ∑ i : Fin n, ‖T (EuclideanSpace.single i 1)‖
    have hD_F_nonneg : 0 ≤ D_F := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hF_norm : ∀ x ∈ F, ‖x‖ ≤ D_F := by
      rintro _ ⟨u, hu, rfl⟩
      have hu_decomp : u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hu_decomp, map_sum]
      calc ‖∑ i : Fin n, T (u i • EuclideanSpace.single i (1 : ℝ))‖
          ≤ ∑ i : Fin n, ‖T (u i • EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |u i| * ‖T (EuclideanSpace.single i (1 : ℝ))‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, 1 * ‖T (EuclideanSpace.single i (1 : ℝ))‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hi := hu i
            rw [abs_le]
            exact ⟨by linarith [hi.1], le_of_lt hi.2⟩
        _ = D_F := by simp [D_F]
    let D_C : ℝ := C.sup' ⟨c₀, hc₀⟩ fun c => ‖c‖
    have hD_C_nonneg : 0 ≤ D_C := le_trans (norm_nonneg c₀) (Finset.le_sup' (fun c => ‖c‖) hc₀)
    have hC_norm : ∀ c ∈ C, ‖c‖ ≤ D_C := fun c hc => Finset.le_sup' (fun c => ‖c‖) hc
    let B : ℝ := D_F + D_C + 2
    have hB_pos : 0 < B := by dsimp [B]; linarith
    -- Lattice itself is a packing (by shifting any c₀ ∈ C back to 0).
    have hlat_pack : IsPacking (latticeSet T) := by
      intro x hx y hy hne
      have hx' : x + c₀ ∈ periodicSet T C :=
        Set.mem_biUnion hc₀ ⟨x, hx, rfl⟩
      have hy' : y + c₀ ∈ periodicSet T C :=
        Set.mem_biUnion hc₀ ⟨y, hy, rfl⟩
      have hne' : x + c₀ ≠ y + c₀ := fun h => hne (add_right_cancel h)
      simpa [dist_eq_norm] using hpack _ hx' _ hy' hne'
    -- Injectivity of (z, c) ↦ T (intVec n z) + c on ℤ^n × C.
    have hpair_inj : ∀ z₁ z₂ : Fin n → ℤ, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
        T (intVec n z₁) + c₁ = T (intVec n z₂) + c₂ → z₁ = z₂ ∧ c₁ = c₂ := by
      intro z₁ z₂ c₁ hc₁ c₂ hc₂ heq
      have hdiff : c₁ - c₂ = T (intVec n (z₂ - z₁)) := by
        rw [intVec_sub, map_sub]
        exact eq_sub_of_add_eq (by
          calc c₁ - c₂ + T (intVec n z₁) = (T (intVec n z₁) + c₁) - c₂ := by abel
            _ = (T (intVec n z₂) + c₂) - c₂ := by rw [heq]
            _ = T (intVec n z₂) := by abel)
      have hc_eq : c₁ = c₂ := hcoset c₁ hc₁ c₂ hc₂ ⟨z₂ - z₁, hdiff.symm⟩
      subst hc_eq
      have hz_eq : T (intVec n z₁) = T (intVec n z₂) := add_right_cancel heq
      exact ⟨intVec_injective n (hT_inj hz_eq), rfl⟩
    let d : ℝ := (C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|
    have hdet_pos : 0 < |LinearMap.det T| := abs_pos.mpr hdet
    have hv1_pos : 0 < (volume (Metric.ball (0 : Euc n) 1)).toReal := volume_unitBall_pos
    -- Upper bound for R > 0.
    have hupper : ∀ R : ℝ, 0 < R →
        packingDensityAt n (periodicSet T C) R ≤ d * ((R + B) / R) ^ n := by
      intro R hR
      let Z_set : Set (Fin n → ℤ) := { z | T (intVec n z) ∈ Metric.ball (0 : Euc n) (R + 1 + D_C) }
      have hZ_fin : Z_set.Finite := by
        have hfin_lat := hlat_pack.finite_inter_ball hn (R + 1 + D_C)
        have hinj : Set.InjOn (fun z : Fin n → ℤ => T (intVec n z)) Z_set :=
          fun _ _ _ _ h => intVec_injective n (hT_inj h)
        refine Set.Finite.of_finite_image (hfin_lat.subset ?_) hinj
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, rfl⟩, hz⟩
      let Z : Finset (Fin n → ℤ) := hZ_fin.toFinset
      have hZ_mem : ∀ z, z ∈ Z ↔ T (intVec n z) ∈ Metric.ball (0 : Euc n) (R + 1 + D_C) :=
        fun z => hZ_fin.mem_toFinset
      -- Every ball in covered (periodicSet T C) meeting ball 0 R has z ∈ Z.
      have hcov_sub : covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R ⊆
          ⋃ z ∈ (Z : Set (Fin n → ℤ)), ⋃ c ∈ (C : Set (Euc n)), Metric.ball (T (intVec n z) + c) 1 := by
        rintro x ⟨hx_cov, hx_R⟩
        simp only [covered, periodicSet, Set.mem_iUnion, Set.mem_image, latticeSet, Set.mem_range] at hx_cov
        rcases hx_cov with ⟨p, ⟨c, hc, _, ⟨z, rfl⟩, rfl⟩, hxp⟩
        simp only [Set.mem_iUnion, Finset.mem_coe]
        refine ⟨z, ?_, c, hc, hxp⟩
        rw [hZ_mem, Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball] at hxp hx_R
        have h1 : ‖T (intVec n z) + c‖ < R + 1 := by
          have htri : dist (T (intVec n z) + c) 0 ≤ dist (T (intVec n z) + c) x + dist x 0 :=
            dist_triangle _ _ _
          rw [dist_comm (T (intVec n z) + c) x, dist_zero_right] at htri
          linarith
        have h2 : ‖T (intVec n z)‖ ≤ ‖T (intVec n z) + c‖ + ‖c‖ := by
          simpa using norm_sub_le (T (intVec n z) + c) c
        have h3 := hC_norm c hc
        linarith
      -- Volume upper bound on covered ∩ ball 0 R.
      have hvol_cov : (volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R)).toReal ≤
          (Z.card : ℝ) * (C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal := by
        have h1 : volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R) ≤
            ∑ z ∈ Z, ∑ c ∈ C, volume (Metric.ball (T (intVec n z) + c) 1) := by
          calc volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R)
              ≤ volume (⋃ z ∈ Z, ⋃ c ∈ C, Metric.ball (T (intVec n z) + c) 1) :=
                measure_mono hcov_sub
            _ ≤ ∑ z ∈ Z, volume (⋃ c ∈ C, Metric.ball (T (intVec n z) + c) 1) :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ z ∈ Z, ∑ c ∈ C, volume (Metric.ball (T (intVec n z) + c) 1) :=
                Finset.sum_le_sum fun z _ => measure_biUnion_finset_le _ _
        have h2 : ∑ z ∈ Z, ∑ c ∈ C, volume (Metric.ball (T (intVec n z) + c) 1) =
            (Z.card : ENNReal) * (C.card : ENNReal) * volume (Metric.ball (0 : Euc n) 1) := by
          have hball : ∀ z c, volume (Metric.ball (T (intVec n z) + c) 1) =
              volume (Metric.ball (0 : Euc n) 1) := fun z c => by
            rw [volume_ball_euc_eq hn _ zero_le_one, one_pow, ENNReal.ofReal_one, one_mul]
          simp [hball, mul_assoc]
        rw [h2] at h1
        have hfin_rhs : (Z.card : ENNReal) * (C.card : ENNReal) * volume (Metric.ball (0 : Euc n) 1) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
            (ne_of_lt measure_ball_lt_top)
        have htr := ENNReal.toReal_mono hfin_rhs h1
        simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc] using htr
      -- Disjoint translated fundamental cells inside ball 0 (R + B).
      have hF_sub : (⋃ z ∈ (Z : Set (Fin n → ℤ)), (fun x => T (intVec n z) + x) '' F) ⊆
          Metric.ball (0 : Euc n) (R + B) := by
        intro y hy
        simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_image] at hy
        rcases hy with ⟨z, hz, x, hxF, rfl⟩
        rw [hZ_mem, Metric.mem_ball, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm : ‖T (intVec n z) + x‖ ≤ ‖T (intVec n z)‖ + ‖x‖ := norm_add_le _ _
        have hx_le := hF_norm x hxF
        dsimp [B]
        linarith
      have hZ_vol : (Z.card : ℝ) * |LinearMap.det T| ≤ (volume (Metric.ball (0 : Euc n) (R + B))).toReal := by
        have hdisj : (Z : Set (Fin n → ℤ)).PairwiseDisjoint fun z => (fun x => T (intVec n z) + x) '' F :=
          hF_disj.subset (Set.subset_univ _)
        have hmeas_tr : ∀ z ∈ Z, MeasurableSet ((fun x => T (intVec n z) + x) '' F) := fun z _ => by
          rw [Set.image_add_left]
          exact hF_meas.preimage (measurable_const_add _)
        have h1 : ∑ z ∈ Z, volume ((fun x => T (intVec n z) + x) '' F) ≤
            volume (Metric.ball (0 : Euc n) (R + B)) := by
          rw [← measure_biUnion_finset hdisj hmeas_tr]
          exact measure_mono hF_sub
        have h2 : ∑ z ∈ Z, volume ((fun x => T (intVec n z) + x) '' F) =
            (Z.card : ENNReal) * ENNReal.ofReal |LinearMap.det T| := by
          have htr_vol : ∀ z, volume ((fun x => T (intVec n z) + x) '' F) =
              ENNReal.ofReal |LinearMap.det T| := fun z => by
            rw [Set.image_add_left, measure_preimage_add, hvol_F]
          rw [Finset.sum_congr rfl fun z _ => htr_vol z, Finset.sum_const, nsmul_eq_mul]
        rw [h2] at h1
        have htr := ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
        exact htr
      -- Combine both bounds.
      have hvolR_eq : (volume (Metric.ball (0 : Euc n) R)).toReal =
          R ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal :=
        volume_ball_toReal_eq hn 0 (le_of_lt hR)
      have hvolRB_eq : (volume (Metric.ball (0 : Euc n) (R + B))).toReal =
          (R + B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal :=
        volume_ball_toReal_eq hn 0 (by linarith)
      have hvolR_pos : 0 < (volume (Metric.ball (0 : Euc n) R)).toReal := by
        rw [hvolR_eq]; positivity
      unfold packingDensityAt
      rw [div_le_iff₀ hvolR_pos]
      have hZ_le : (Z.card : ℝ) ≤ (R + B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T| := by
        rw [le_div_iff₀ hdet_pos]
        rwa [← hvolRB_eq]
      calc (volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R)).toReal
          ≤ (Z.card : ℝ) * (C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal := hvol_cov
        _ = (Z.card : ℝ) * ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal) := by ring
        _ ≤ ((R + B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
              ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal) :=
            mul_le_mul_of_nonneg_right hZ_le (by positivity)
        _ = d * ((R + B) / R) ^ n * (volume (Metric.ball (0 : Euc n) R)).toReal := by
            rw [hvolR_eq, div_pow]
            dsimp [d]
            have hR_ne : R ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hR)
            calc ((R + B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal)
                = ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    (R + B) ^ n * 1 * (volume (Metric.ball (0 : Euc n) 1)).toReal := by ring
              _ = ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    (R + B) ^ n * (R ^ n / R ^ n) * (volume (Metric.ball (0 : Euc n) 1)).toReal := by
                  rw [div_self hR_ne]
              _ = ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    ((R + B) ^ n / R ^ n) * (R ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal) := by
                  ring
    -- Lower bound for R > B.
    have hlower : ∀ R : ℝ, B < R →
        d * ((R - B) / R) ^ n ≤ packingDensityAt n (periodicSet T C) R := by
      intro R hR_gt
      have hR : 0 < R := lt_trans hB_pos hR_gt
      let Z_set : Set (Fin n → ℤ) :=
        { z | ∀ c ∈ C, Metric.ball (T (intVec n z) + c) 1 ⊆ Metric.ball (0 : Euc n) R }
      have hZ_fin : Z_set.Finite := by
        have hfin_lat := hlat_pack.finite_inter_ball hn (R + D_C + 1)
        have hinj : Set.InjOn (fun z : Fin n → ℤ => T (intVec n z)) Z_set :=
          fun _ _ _ _ h => intVec_injective n (hT_inj h)
        refine Set.Finite.of_finite_image (hfin_lat.subset ?_) hinj
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨⟨z, rfl⟩, ?_⟩
        have hsub0 := hz c₀ hc₀ (Metric.mem_ball_self one_pos)
        rw [Metric.mem_ball, dist_zero_right] at hsub0 ⊢
        have h1 : ‖T (intVec n z)‖ ≤ ‖T (intVec n z) + c₀‖ + ‖c₀‖ := by
          simpa using norm_sub_le (T (intVec n z) + c₀) c₀
        have h2 := hC_norm c₀ hc₀
        linarith
      let Z : Finset (Fin n → ℤ) := hZ_fin.toFinset
      have hZ_mem : ∀ z, z ∈ Z ↔ ∀ c ∈ C, Metric.ball (T (intVec n z) + c) 1 ⊆ Metric.ball (0 : Euc n) R :=
        fun z => hZ_fin.mem_toFinset
      -- ball 0 (R - B) is covered by ⋃ z ∈ Z, (T (intVec n z) + F).
      have hball_sub : Metric.ball (0 : Euc n) (R - B) ⊆
          ⋃ z ∈ (Z : Set (Fin n → ℤ)), (fun x => T (intVec n z) + x) '' F := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        let y : Euc n := eT.symm x
        let z : Fin n → ℤ := fun i => ⌊y i⌋
        let u : Euc n := y - intVec n z
        have hu_cube : u ∈ unitHalfOpenCube n := by
          intro i
          change y i - (⌊y i⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1
          exact ⟨sub_nonneg.mpr (Int.floor_le (y i)),
                 sub_lt_iff_lt_add'.mpr (by linarith [Int.lt_floor_add_one (y i)])⟩
        have hx_eq : x = T (intVec n z) + T u := by
          have : T (intVec n z) + T u = T y := by
            rw [← map_add]; dsimp [u]; rw [add_sub_cancel]
          rw [this]
          exact (eT.apply_symm_apply x).symm
        have hTu_F : T u ∈ F := ⟨u, hu_cube, rfl⟩
        have hz_in : z ∈ Z := by
          rw [hZ_mem]
          intro c hc w hw
          rw [Metric.mem_ball] at hw
          rw [Metric.mem_ball, dist_zero_right]
          have hTz : ‖T (intVec n z)‖ ≤ ‖x‖ + ‖T u‖ := by
            have : T (intVec n z) = x - T u := by rw [hx_eq]; abel
            rw [this]; exact norm_sub_le _ _
          have hw1 : ‖w‖ ≤ dist w (T (intVec n z) + c) + ‖T (intVec n z) + c‖ := by
            have := dist_triangle w (T (intVec n z) + c) 0
            simpa [dist_zero_right] using this
          have hTzc : ‖T (intVec n z) + c‖ ≤ ‖T (intVec n z)‖ + ‖c‖ := norm_add_le _ _
          have hTu_le := hF_norm (T u) hTu_F
          have hc_le := hC_norm c hc
          dsimp [B] at hx
          linarith
        simp only [Set.mem_iUnion, Finset.mem_coe]
        exact ⟨z, hz_in, T u, hTu_F, hx_eq.symm⟩
      -- Volume lower bound on Z.card * |det T|.
      have hZ_vol_ge : (volume (Metric.ball (0 : Euc n) (R - B))).toReal ≤
          (Z.card : ℝ) * |LinearMap.det T| := by
        have h1 : volume (Metric.ball (0 : Euc n) (R - B)) ≤
            ∑ z ∈ Z, volume ((fun x => T (intVec n z) + x) '' F) := by
          calc volume (Metric.ball (0 : Euc n) (R - B))
              ≤ volume (⋃ z ∈ Z, (fun x => T (intVec n z) + x) '' F) := measure_mono hball_sub
            _ ≤ ∑ z ∈ Z, volume ((fun x => T (intVec n z) + x) '' F) := measure_biUnion_finset_le _ _
        have h2 : ∑ z ∈ Z, volume ((fun x => T (intVec n z) + x) '' F) =
            (Z.card : ENNReal) * ENNReal.ofReal |LinearMap.det T| := by
          have htr_vol : ∀ z, volume ((fun x => T (intVec n z) + x) '' F) =
              ENNReal.ofReal |LinearMap.det T| := fun z => by
            rw [Set.image_add_left, measure_preimage_add, hvol_F]
          rw [Finset.sum_congr rfl fun z _ => htr_vol z, Finset.sum_const, nsmul_eq_mul]
        rw [h2] at h1
        have hfin : (Z.card : ENNReal) * ENNReal.ofReal |LinearMap.det T| ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
        have htr := ENNReal.toReal_mono hfin h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
        exact htr
      -- Disjoint unit balls indexed by Z ×ˢ C inside covered (periodicSet T C) ∩ ball 0 R.
      let P : Finset ((Fin n → ℤ) × Euc n) := Z ×ˢ C
      have hballs_sub : (⋃ p ∈ (P : Set ((Fin n → ℤ) × Euc n)),
          Metric.ball (T (intVec n p.1) + p.2) 1) ⊆
          covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R := by
        intro x hx
        simp only [P, Set.mem_iUnion, Finset.mem_coe, Finset.mem_product] at hx
        rcases hx with ⟨⟨z, c⟩, ⟨hz, hc⟩, hxb⟩
        refine ⟨?_, (hZ_mem z).mp hz c hc hxb⟩
        exact Set.mem_biUnion (Set.mem_biUnion hc ⟨T (intVec n z), ⟨z, rfl⟩, rfl⟩) hxb
      have hballs_disj : (P : Set ((Fin n → ℤ) × Euc n)).PairwiseDisjoint
          fun p => Metric.ball (T (intVec n p.1) + p.2) 1 := by
        rintro ⟨z₁, c₁⟩ h1 ⟨z₂, c₂⟩ h2 hne
        simp only [P, Finset.mem_coe, Finset.mem_product] at h1 h2
        have hc_ne : T (intVec n z₁) + c₁ ≠ T (intVec n z₂) + c₂ := by
          intro heq
          obtain ⟨hz, hc⟩ := hpair_inj z₁ z₂ c₁ h1.2 c₂ h2.2 heq
          exact hne (Prod.ext hz hc)
        exact hpack.pairwiseDisjoint_balls
          (Set.mem_biUnion h1.2 ⟨T (intVec n z₁), ⟨z₁, rfl⟩, rfl⟩)
          (Set.mem_biUnion h2.2 ⟨T (intVec n z₂), ⟨z₂, rfl⟩, rfl⟩) hc_ne
      have hvol_cov_ge : (Z.card : ℝ) * (C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal ≤
          (volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R)).toReal := by
        have h1 : ∑ p ∈ P, volume (Metric.ball (T (intVec n p.1) + p.2) 1) ≤
            volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R) := by
          rw [← measure_biUnion_finset hballs_disj (fun _ _ => measurableSet_ball)]
          exact measure_mono hballs_sub
        have h2 : ∑ p ∈ P, volume (Metric.ball (T (intVec n p.1) + p.2) 1) =
            (Z.card : ENNReal) * (C.card : ENNReal) * volume (Metric.ball (0 : Euc n) 1) := by
          have hball : ∀ p : (Fin n → ℤ) × Euc n, volume (Metric.ball (T (intVec n p.1) + p.2) 1) =
              volume (Metric.ball (0 : Euc n) 1) := fun p => by
            rw [volume_ball_euc_eq hn _ zero_le_one, one_pow, ENNReal.ofReal_one, one_mul]
          rw [Finset.sum_congr rfl fun p _ => hball p, Finset.sum_const, Finset.card_product,
            nsmul_eq_mul, Nat.cast_mul]
        rw [h2] at h1
        have hfin_cov : volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top)
        have htr := ENNReal.toReal_mono hfin_cov h1
        simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc] using htr
      -- Combine bounds.
      have hvolR_eq : (volume (Metric.ball (0 : Euc n) R)).toReal =
          R ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal :=
        volume_ball_toReal_eq hn 0 (le_of_lt hR)
      have hvolRB_eq : (volume (Metric.ball (0 : Euc n) (R - B))).toReal =
          (R - B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal :=
        volume_ball_toReal_eq hn 0 (by linarith)
      have hvolR_pos : 0 < (volume (Metric.ball (0 : Euc n) R)).toReal := by
        rw [hvolR_eq]; positivity
      unfold packingDensityAt
      rw [le_div_iff₀ hvolR_pos]
      have hZ_ge : (R - B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T| ≤
          (Z.card : ℝ) := by
        rw [div_le_iff₀ hdet_pos]
        rwa [← hvolRB_eq]
      calc d * ((R - B) / R) ^ n * (volume (Metric.ball (0 : Euc n) R)).toReal
          = ((R - B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
              ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal) := by
            rw [hvolR_eq, div_pow]
            dsimp [d]
            have hR_ne : R ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hR)
            calc ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    ((R - B) ^ n / R ^ n) * (R ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal)
                = ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    (R - B) ^ n * (R ^ n / R ^ n) * (volume (Metric.ball (0 : Euc n) 1)).toReal := by
                  ring
              _ = ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    (R - B) ^ n * 1 * (volume (Metric.ball (0 : Euc n) 1)).toReal := by
                  rw [div_self hR_ne]
              _ = ((R - B) ^ n * (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|) *
                    ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal) := by ring
        _ ≤ (Z.card : ℝ) * ((C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal) :=
            mul_le_mul_of_nonneg_right hZ_ge (by positivity)
        _ = (Z.card : ℝ) * (C.card : ℝ) * (volume (Metric.ball (0 : Euc n) 1)).toReal := by ring
        _ ≤ (volume (covered (periodicSet T C) ∩ Metric.ball (0 : Euc n) R)).toReal := hvol_cov_ge
    -- Squeeze both bounds as R → ∞.
    have htend_lo : Filter.Tendsto (fun R : ℝ => d * ((R - B) / R) ^ n) Filter.atTop (nhds d) := by
      have hinv : Filter.Tendsto (fun R : ℝ => B / R) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub : Filter.Tendsto (fun R : ℝ => 1 - B / R) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hinv
      have hpow : Filter.Tendsto (fun R : ℝ => d * (1 - B / R) ^ n) Filter.atTop (nhds d) := by
        simpa using tendsto_const_nhds.mul (hsub.pow n)
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hR_ne : R ≠ 0 := ne_of_gt hR
      congr 2
      field_simp
    have htend_hi : Filter.Tendsto (fun R : ℝ => d * ((R + B) / R) ^ n) Filter.atTop (nhds d) := by
      have hinv : Filter.Tendsto (fun R : ℝ => B / R) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd : Filter.Tendsto (fun R : ℝ => 1 + B / R) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hinv
      have hpow : Filter.Tendsto (fun R : ℝ => d * (1 + B / R) ^ n) Filter.atTop (nhds d) := by
        simpa using tendsto_const_nhds.mul (hadd.pow n)
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hR_ne : R ≠ 0 := ne_of_gt hR
      congr 2
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop B] with R hR using hlower R hR
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR using hupper R hR

/-- **Exact Lattice Packing Density Theorem**: Any full-rank lattice packing `latticeSet T` in `ℝ^n`
(`n ≥ 1`) has asymptotic density `volume(B_n(0, 1)) / |det T|`. -/
theorem tendsto_packingDensityAt_lattice {n : ℕ} (hn : 1 ≤ n)
    (T : Euc n →ₗ[ℝ] Euc n) (hdet : LinearMap.det T ≠ 0)
    (hpack : IsPacking (latticeSet T)) :
    Filter.Tendsto (packingDensityAt n (latticeSet T)) Filter.atTop
      (nhds ((volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T|)) := by
  rw [latticeSet_eq_periodicSet_singleton] at hpack ⊢
  have h := tendsto_packingDensityAt_periodic hn T hdet {0}
    (fun c₁ h₁ c₂ h₂ _ => by simp only [Finset.mem_singleton] at h₁ h₂; rw [h₁, h₂])
    hpack
  simpa using h

theorem upperDensity_lattice {n : ℕ} (hn : 1 ≤ n)
    (T : Euc n →ₗ[ℝ] Euc n) (hdet : LinearMap.det T ≠ 0)
    (hpack : IsPacking (latticeSet T)) :
    upperDensity n (latticeSet T) =
      (volume (Metric.ball (0 : Euc n) 1)).toReal / |LinearMap.det T| :=
  upperDensity_eq_of_tendsto (tendsto_packingDensityAt_lattice hn T hdet hpack)

end

end Kepler
