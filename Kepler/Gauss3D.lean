module

public import Kepler.Packing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gauss's 3D Lattice Kepler Theorem (1831)

We prove that every 3-dimensional lattice sphere packing `Λ = T(ℤ^3)` (`IsPacking (latticeSet T)`)
has covolume `|det T| ≥ 4 * √2` and exact asymptotic packing density `≤ π / √18` (Hermite's
constant `γ₃³ = 2`), achieved by the face-centered cubic (FCC) lattice.

The proof constructs a Minkowski-reduced basis `(v₁, v₂, v₃)` via successive minima, proves
`Λ = ℤ v₁ + ℤ v₂ + ℤ v₃` via an exact 8-point convexity identity (avoiding any index/quotient
group machinery), and proves the sharp Gram-determinant inequality
`det(v₁, v₂, v₃)² ≥ (1 / 2) * ‖v₁‖² * ‖v₂‖² * ‖v₃‖²`.
-/

@[expose] public section

namespace Kepler

open MeasureTheory Filter Topology

noncomputable section

/-! ### Part 1: Linear Map From Three Basis Vectors and Gram Determinant Identity -/

/-- The linear map `Euc 3 →ₗ[ℝ] Euc 3` sending the standard basis vectors `e₀, e₁, e₂` to
`v₀, v₁, v₂`. -/
def basisMap3 (v : Fin 3 → Euc 3) : Euc 3 →ₗ[ℝ] Euc 3 where
  toFun x := x 0 • v 0 + x 1 • v 1 + x 2 • v 2
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

theorem basisMap3_single (v : Fin 3 → Euc 3) (j : Fin 3) :
    basisMap3 v (EuclideanSpace.single j 1) = v j := by
  fin_cases j <;> simp [basisMap3]

theorem basisMap3_intVec (v : Fin 3 → Euc 3) (z : Fin 3 → ℤ) :
    basisMap3 v (intVec 3 z) = (z 0 : ℝ) • v 0 + (z 1 : ℝ) • v 1 + (z 2 : ℝ) • v 2 := rfl

theorem basisMap3_eq_sum (v : Fin 3 → Euc 3) (x : Euc 3) :
    basisMap3 v x = ∑ j : Fin 3, x j • v j := by
  simp [basisMap3, Fin.sum_univ_three]

/-- Column matrix of three vectors `v : Fin 3 → Euc 3`. -/
def colMatrix3 (v : Fin 3 → Euc 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v j i

theorem det_basisMap3_eq_det_colMatrix3 (v : Fin 3 → Euc 3) :
    LinearMap.det (basisMap3 v) = (colMatrix3 v).det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hb : b j = EuclideanSpace.single j 1 := by
    ext k; simp [b, EuclideanSpace.basisFun_apply]
  rw [hb, basisMap3_single]
  simp [b, colMatrix3, EuclideanSpace.basisFun_repr]

theorem inner_euc3_eq_sum (u w : Euc 3) :
    @inner ℝ (Euc 3) _ u w = ∑ k : Fin 3, u k * w k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem norm_sq_euc3_eq_inner (u : Euc 3) :
    ‖u‖ ^ 2 = @inner ℝ (Euc 3) _ u u :=
  (real_inner_self_eq_norm_sq u).symm

/-- **Gram Determinant Formula in `ℝ³`**:
`det(v₀, v₁, v₂)² = a b c + 2 x y z - a x² - b y² - c z²`,
where `a = ‖v₀‖²`, `b = ‖v₁‖²`, `c = ‖v₂‖²`, `x = ⟨v₁, v₂⟩`, `y = ⟨v₀, v₂⟩`, `z = ⟨v₀, v₁⟩`. -/
theorem det_basisMap3_sq (v : Fin 3 → Euc 3) :
    (LinearMap.det (basisMap3 v)) ^ 2 =
      ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 * ‖v 2‖ ^ 2 +
        2 * (@inner ℝ (Euc 3) _ (v 1) (v 2)) * (@inner ℝ (Euc 3) _ (v 0) (v 2)) *
          (@inner ℝ (Euc 3) _ (v 0) (v 1)) -
        ‖v 0‖ ^ 2 * (@inner ℝ (Euc 3) _ (v 1) (v 2)) ^ 2 -
        ‖v 1‖ ^ 2 * (@inner ℝ (Euc 3) _ (v 0) (v 2)) ^ 2 -
        ‖v 2‖ ^ 2 * (@inner ℝ (Euc 3) _ (v 0) (v 1)) ^ 2 := by
  rw [det_basisMap3_eq_det_colMatrix3]
  let M := colMatrix3 v
  have hsq : M.det ^ 2 = (M.transpose * M).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hsq, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3, (M.transpose * M) i j = @inner ℝ (Euc 3) _ (v i) (v j) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, colMatrix3, Matrix.of_apply]
    rw [inner_euc3_eq_sum]
  simp only [hentry]
  have h00 : @inner ℝ (Euc 3) _ (v 0) (v 0) = ‖v 0‖ ^ 2 := real_inner_self_eq_norm_sq (v 0)
  have h11 : @inner ℝ (Euc 3) _ (v 1) (v 1) = ‖v 1‖ ^ 2 := real_inner_self_eq_norm_sq (v 1)
  have h22 : @inner ℝ (Euc 3) _ (v 2) (v 2) = ‖v 2‖ ^ 2 := real_inner_self_eq_norm_sq (v 2)
  have h10 : @inner ℝ (Euc 3) _ (v 1) (v 0) = @inner ℝ (Euc 3) _ (v 0) (v 1) := real_inner_comm _ _
  have h20 : @inner ℝ (Euc 3) _ (v 2) (v 0) = @inner ℝ (Euc 3) _ (v 0) (v 2) := real_inner_comm _ _
  have h21 : @inner ℝ (Euc 3) _ (v 2) (v 1) = @inner ℝ (Euc 3) _ (v 1) (v 2) := real_inner_comm _ _
  rw [h00, h11, h22, h10, h20, h21]
  ring

/-! ### Part 2: Sharp Algebraic Inequality for Minkowski-Reduced 3D Gram Matrices -/

/-- Case 1 (`X, Y, Z ≥ 0`): multilinear reduction to the 8 corners of `[0, b/2] × [0, a/2] × [0, a/2]`. -/
private theorem gram_ge_half_nonneg {a b c X Y Z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hX0 : 0 ≤ X) (hX1 : 2 * X ≤ b)
    (hY0 : 0 ≤ Y) (hY1 : 2 * Y ≤ a)
    (hZ0 : 0 ≤ Z) (hZ1 : 2 * Z ≤ a) :
    a * b * c / 2 ≤ a * b * c + 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - c * Z ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  let α : ℝ := 2 * X / b
  let β : ℝ := 2 * Y / a
  let γ : ℝ := 2 * Z / a
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by dsimp [α]; exact (div_le_one hb).mpr hX1
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by dsimp [β]; exact (div_le_one ha).mpr hY1
  have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp [γ]; exact (div_le_one ha).mpr hZ1
  have hXeq : X = α * (b / 2) := by dsimp [α]; field_simp
  have hYeq : Y = β * (a / 2) := by dsimp [β]; field_simp
  have hZeq : Z = γ * (a / 2) := by dsimp [γ]; field_simp
  have hαsq : α ^ 2 ≤ α := by nlinarith only [hα0, hα1]
  have hβsq : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
  have hγsq : γ ^ 2 ≤ γ := by nlinarith only [hγ0, hγ1]
  -- Step 1: Bound the quadratic from below by its multilinear corner interpolation.
  have hquad_ge :
      a * b * c / 2 + a ^ 2 * b / 4 * α * β * γ -
        a * b ^ 2 / 4 * α - a ^ 2 * b / 4 * β - a ^ 2 * c / 4 * γ ≤
      a * b * c / 2 + 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - c * Z ^ 2 := by
    rw [hXeq, hYeq, hZeq]
    have h1 : a * (α * (b / 2)) ^ 2 ≤ a * b ^ 2 / 4 * α := by
      have : a * (α * (b / 2)) ^ 2 = a * b ^ 2 / 4 * α ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hαsq (by positivity)
    have h2 : b * (β * (a / 2)) ^ 2 ≤ a ^ 2 * b / 4 * β := by
      have : b * (β * (a / 2)) ^ 2 = a ^ 2 * b / 4 * β ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hβsq (by positivity)
    have h3 : c * (γ * (a / 2)) ^ 2 ≤ a ^ 2 * c / 4 * γ := by
      have : c * (γ * (a / 2)) ^ 2 = a ^ 2 * c / 4 * γ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hγsq (by positivity)
    have h4 : 2 * (α * (b / 2)) * (β * (a / 2)) * (γ * (a / 2)) =
        a ^ 2 * b / 4 * α * β * γ := by ring
    linarith only [h1, h2, h3, h4]
  -- Step 2: Express the multilinear function as a convex combination of its 8 corner values.
  have hcorners :
      a * b * c / 2 + a ^ 2 * b / 4 * α * β * γ -
        a * b ^ 2 / 4 * α - a ^ 2 * b / 4 * β - a ^ 2 * c / 4 * γ =
      (1 - α) * (1 - β) * (1 - γ) * (a * b * c / 2) +
      α * (1 - β) * (1 - γ) * (a * b * c / 2 - a * b ^ 2 / 4) +
      (1 - α) * β * (1 - γ) * (a * b * c / 2 - a ^ 2 * b / 4) +
      (1 - α) * (1 - β) * γ * (a * b * c / 2 - a ^ 2 * c / 4) +
      α * β * (1 - γ) * (a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * b / 4) +
      α * (1 - β) * γ * (a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * c / 4) +
      (1 - α) * β * γ * (a * b * c / 2 - a ^ 2 * b / 4 - a ^ 2 * c / 4) +
      α * β * γ * (a * b * c / 2 + a ^ 2 * b / 4 - a * b ^ 2 / 4 - a ^ 2 * b / 4 - a ^ 2 * c / 4) := by
    ring
  have hc000 : 0 ≤ a * b * c / 2 := by positivity
  have hc100 : 0 ≤ a * b * c / 2 - a * b ^ 2 / 4 := by
    have : a * b * c / 2 - a * b ^ 2 / 4 = a * b * (2 * c - b) / 4 := by ring
    rw [this]
    have : 0 ≤ 2 * c - b := by linarith only [hb, hbc]
    positivity
  have hc010 : 0 ≤ a * b * c / 2 - a ^ 2 * b / 4 := by
    have : a * b * c / 2 - a ^ 2 * b / 4 = a * b * (2 * c - a) / 4 := by ring
    rw [this]
    have : 0 ≤ 2 * c - a := by linarith only [ha, hab, hbc]
    positivity
  have hc001 : 0 ≤ a * b * c / 2 - a ^ 2 * c / 4 := by
    have : a * b * c / 2 - a ^ 2 * c / 4 = a * c * (2 * b - a) / 4 := by ring
    rw [this]
    have : 0 ≤ 2 * b - a := by linarith only [ha, hab]
    positivity
  have hc110 : 0 ≤ a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * b / 4 := by
    have : a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * b / 4 = a * b * ((c - b) + (c - a)) / 4 := by ring
    rw [this]
    have : 0 ≤ (c - b) + (c - a) := by linarith only [hab, hbc]
    positivity
  have hc101 : 0 ≤ a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * c / 4 := by
    have : a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * c / 4 =
        a * (b * (c - b) + c * (b - a)) / 4 := by ring
    rw [this]
    have h1 : 0 ≤ b * (c - b) := mul_nonneg (le_of_lt hb) (by linarith only [hbc])
    have h2 : 0 ≤ c * (b - a) := mul_nonneg (le_of_lt hc) (by linarith only [hab])
    positivity
  have hc011 : 0 ≤ a * b * c / 2 - a ^ 2 * b / 4 - a ^ 2 * c / 4 := by
    have : a * b * c / 2 - a ^ 2 * b / 4 - a ^ 2 * c / 4 =
        a * (b * (c - a) + c * (b - a)) / 4 := by ring
    rw [this]
    have h1 : 0 ≤ b * (c - a) := mul_nonneg (le_of_lt hb) (by linarith only [hab, hbc])
    have h2 : 0 ≤ c * (b - a) := mul_nonneg (le_of_lt hc) (by linarith only [hab])
    positivity
  have hc111 : 0 ≤ a * b * c / 2 + a ^ 2 * b / 4 - a * b ^ 2 / 4 - a ^ 2 * b / 4 - a ^ 2 * c / 4 := by
    have : a * b * c / 2 + a ^ 2 * b / 4 - a * b ^ 2 / 4 - a ^ 2 * b / 4 - a ^ 2 * c / 4 =
        a * b * c / 2 - a * b ^ 2 / 4 - a ^ 2 * c / 4 := by ring
    rw [this]; exact hc101
  have h1α : 0 ≤ 1 - α := by linarith only [hα1]
  have h1β : 0 ≤ 1 - β := by linarith only [hβ1]
  have h1γ : 0 ≤ 1 - γ := by linarith only [hγ1]
  have hmulti_nonneg :
      0 ≤ a * b * c / 2 + a ^ 2 * b / 4 * α * β * γ -
        a * b ^ 2 / 4 * α - a ^ 2 * b / 4 * β - a ^ 2 * c / 4 * γ := by
    rw [hcorners]
    positivity
  linarith only [hquad_ge, hmulti_nonneg]

/-- Case 2 (`x * y * z < 0`, written with `X = |x|, Y = |y|, Z = |z|` and `X + Y + Z ≤ (a + b) / 2`). -/
private theorem gram_ge_half_neg {a b c X Y Z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hX0 : 0 ≤ X) (hX1 : 2 * X ≤ b)
    (hY0 : 0 ≤ Y) (hY1 : 2 * Y ≤ a)
    (hZ0 : 0 ≤ Z) (hZ1 : 2 * Z ≤ a)
    (hsum : 2 * (X + Y + Z) ≤ a + b) :
    a * b * c / 2 ≤ a * b * c - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - c * Z ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  -- Reduce c down to b since coefficient of c is a * b / 2 - Z^2 ≥ 0.
  have hc_coeff : 0 ≤ a * b / 2 - Z ^ 2 := by
    have hZsq : Z ^ 2 ≤ (a / 2) ^ 2 := by nlinarith
    have : a * b / 2 - (a / 2) ^ 2 = a * (2 * b - a) / 4 := by ring
    nlinarith
  have hred_c :
      a * b ^ 2 / 2 - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - b * Z ^ 2 ≤
      a * b * c / 2 - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - c * Z ^ 2 := by
    have hdiff :
        (a * b * c / 2 - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - c * Z ^ 2) -
        (a * b ^ 2 / 2 - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - b * Z ^ 2) =
        (c - b) * (a * b / 2 - Z ^ 2) := by ring
    have hnn : 0 ≤ (c - b) * (a * b / 2 - Z ^ 2) := mul_nonneg (by linarith) hc_coeff
    linarith
  have hH_nonneg : 0 ≤ a * b ^ 2 / 2 - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - b * Z ^ 2 := by
    have hrewrite :
        a * b ^ 2 / 2 - 2 * X * Y * Z - a * X ^ 2 - b * Y ^ 2 - b * Z ^ 2 =
        a * b ^ 2 / 2 - a * X ^ 2 - b * (Y + Z) ^ 2 + 2 * (b - X) * (Y * Z) := by ring
    rw [hrewrite]
    have hbX : 0 ≤ b - X := by linarith
    by_cases hS : Y + Z ≤ a / 2
    · have hYZ : 0 ≤ Y * Z := mul_nonneg hY0 hZ0
      have hterm : 0 ≤ 2 * (b - X) * (Y * Z) := by positivity
      have hXsq : X ^ 2 ≤ (b / 2) ^ 2 := by nlinarith
      have hSsq : (Y + Z) ^ 2 ≤ (a / 2) ^ 2 := by nlinarith
      have h1 : a * X ^ 2 ≤ a * (b / 2) ^ 2 := mul_le_mul_of_nonneg_left hXsq (le_of_lt ha)
      have h2 : b * (Y + Z) ^ 2 ≤ b * (a / 2) ^ 2 := mul_le_mul_of_nonneg_left hSsq (le_of_lt hb)
      have h3 : 0 ≤ a * b ^ 2 / 2 - a * (b / 2) ^ 2 - b * (a / 2) ^ 2 := by
        have : a * b ^ 2 / 2 - a * (b / 2) ^ 2 - b * (a / 2) ^ 2 = a * b * (b - a) / 4 := by ring
        rw [this]; nlinarith
      linarith
    · push Not at hS
      set t : ℝ := Y + Z - a / 2 with ht_def
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ a / 2 := by linarith
      have hYZ_ge : a * t / 2 ≤ Y * Z := by
        have hprod : 0 ≤ (a / 2 - Y) * (a / 2 - Z) := mul_nonneg (by linarith) (by linarith)
        have hexp : (a / 2 - Y) * (a / 2 - Z) = Y * Z - a * t / 2 := by
          rw [ht_def]; ring
        linarith
      have hX_ub : X ≤ b / 2 - t := by linarith
      have hterm : (b - X) * (a * t) ≤ 2 * (b - X) * (Y * Z) := by
        have : (b - X) * (a * t) = 2 * (b - X) * (a * t / 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hYZ_ge (by linarith)
      have hXmono : a * X ^ 2 + a * t * X ≤ a * (b / 2 - t) ^ 2 + a * t * (b / 2 - t) := by
        have hsq : X ^ 2 ≤ (b / 2 - t) ^ 2 := by nlinarith
        have h1 : a * X ^ 2 ≤ a * (b / 2 - t) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt ha)
        have h2 : a * t * X ≤ a * t * (b / 2 - t) :=
          mul_le_mul_of_nonneg_left hX_ub (mul_nonneg (le_of_lt ha) ht0)
        linarith
      have hYZ_eq : Y + Z = a / 2 + t := by linarith
      have hfinal :
          a * b ^ 2 / 2 - a * (b / 2 - t) ^ 2 - b * (a / 2 + t) ^ 2 +
            (b - (b / 2 - t)) * (a * t) =
          b * (a * (b - a) / 4 + t * (a / 2 - t)) := by ring
      have hpos_final : 0 ≤ b * (a * (b - a) / 4 + t * (a / 2 - t)) := by
        have h1 : 0 ≤ a * (b - a) / 4 := by nlinarith
        have h2 : 0 ≤ t * (a / 2 - t) := mul_nonneg ht0 (by linarith)
        nlinarith
      rw [hYZ_eq]
      have hsplit :
          a * b ^ 2 / 2 - a * X ^ 2 - b * (a / 2 + t) ^ 2 + (b - X) * (a * t) =
          a * b ^ 2 / 2 - b * (a / 2 + t) ^ 2 + b * (a * t) - (a * X ^ 2 + a * t * X) := by ring
      have hsplit2 :
          a * b ^ 2 / 2 - a * (b / 2 - t) ^ 2 - b * (a / 2 + t) ^ 2 +
            (b - (b / 2 - t)) * (a * t) =
          a * b ^ 2 / 2 - b * (a / 2 + t) ^ 2 + b * (a * t) -
            (a * (b / 2 - t) ^ 2 + a * t * (b / 2 - t)) := by ring
      linarith
  linarith

/-- **Full Minkowski-Reduced 3D Gram Inequality**:
For any positive-definite 3×3 Gram matrix satisfying Minkowski's reduction inequalities,
`det(G) ≥ (1 / 2) * a * b * c`. -/
theorem gram_ge_half_of_minkowski_reduced {a b c x y z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hz : 2 * |z| ≤ a) (hy : 2 * |y| ≤ a) (hx : 2 * |x| ≤ b)
    (h11 : 0 ≤ a + b + 2 * z + 2 * y + 2 * x)
    (hm1 : 0 ≤ a + b - 2 * z - 2 * y + 2 * x)
    (h1m : 0 ≤ a + b - 2 * z + 2 * y - 2 * x)
    (hmm : 0 ≤ a + b + 2 * z - 2 * y - 2 * x) :
    a * b * c / 2 ≤ a * b * c + 2 * x * y * z - a * x ^ 2 - b * y ^ 2 - c * z ^ 2 := by
  have hxsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hysq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hzsq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  by_cases hsign : 0 ≤ x * y * z
  · have hprod : 2 * x * y * z = 2 * |x| * |y| * |z| := by
      have h1 : x * y * z = |x| * |y| * |z| := by
        rw [← abs_mul, ← abs_mul, abs_of_nonneg hsign]
      calc 2 * x * y * z = 2 * (x * y * z) := by ring
        _ = 2 * (|x| * |y| * |z|) := by rw [h1]
        _ = 2 * |x| * |y| * |z| := by ring
    rw [hprod, hxsq, hysq, hzsq]
    exact gram_ge_half_nonneg ha hab hbc (abs_nonneg x) hx (abs_nonneg y) hy (abs_nonneg z) hz
  · push Not at hsign
    have hprod : 2 * x * y * z = -(2 * |x| * |y| * |z|) := by
      have h1 : x * y * z = -(|x| * |y| * |z|) := by
        rw [← abs_mul, ← abs_mul, abs_of_neg hsign, neg_neg]
      calc 2 * x * y * z = 2 * (x * y * z) := by ring
        _ = 2 * -(|x| * |y| * |z|) := by rw [h1]
        _ = -(2 * |x| * |y| * |z|) := by ring
    have hsum : 2 * (|x| + |y| + |z|) ≤ a + b := by
      rcases lt_or_ge x 0 with hxlt | hxge <;>
      rcases lt_or_ge y 0 with hylt | hyge <;>
      rcases lt_or_ge z 0 with hzlt | hzge
      · rw [abs_of_neg hxlt, abs_of_neg hylt, abs_of_neg hzlt]; linarith
      · exfalso; have : 0 ≤ x * y * z := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hxlt) (le_of_lt hylt)) hzge; linarith
      · exfalso
        have : 0 ≤ x * y * z := by
          rw [mul_comm x y, mul_assoc]
          exact mul_nonneg hyge (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hxlt) (le_of_lt hzlt))
        linarith
      · rw [abs_of_neg hxlt, abs_of_nonneg hyge, abs_of_nonneg hzge]; linarith
      · exfalso
        have : 0 ≤ x * y * z := by
          rw [mul_assoc]
          exact mul_nonneg hxge (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hylt) (le_of_lt hzlt))
        linarith
      · rw [abs_of_nonneg hxge, abs_of_neg hylt, abs_of_nonneg hzge]; linarith
      · rw [abs_of_nonneg hxge, abs_of_nonneg hyge, abs_of_neg hzlt]; linarith
      · exfalso; have : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hxge hyge) hzge; linarith
    have hrew :
        a * b * c + 2 * x * y * z - a * x ^ 2 - b * y ^ 2 - c * z ^ 2 =
        a * b * c - 2 * |x| * |y| * |z| - a * |x| ^ 2 - b * |y| ^ 2 - c * |z| ^ 2 := by
      rw [hprod, hxsq, hysq, hzsq]; ring
    rw [hrew]
    exact gram_ge_half_neg ha hab hbc (abs_nonneg x) hx (abs_nonneg y) hy (abs_nonneg z) hz hsum

/-! ### Part 3: The 8-Point Convexity Identity and Minkowski's 3D Basis Theorem -/

/-- Exact 8-point variance identity in any real inner product space:
taking independent Bernoulli weights `(1 - a_i, a_i)` on `ε_i ∈ {0, 1}` cancels all cross terms
and equals `∑_i a_i (1 - a_i) ‖v_i‖²`. -/
private theorem bernoulli_norm_sq_avg_3 (v₀ v₁ v₂ : Euc 3) (a₀ a₁ a₂ : ℝ) :
    (1 - a₀) * (1 - a₁) * (1 - a₂) * ‖a₀ • v₀ + a₁ • v₁ + a₂ • v₂‖ ^ 2 +
    a₀ * (1 - a₁) * (1 - a₂) * ‖(a₀ - 1) • v₀ + a₁ • v₁ + a₂ • v₂‖ ^ 2 +
    (1 - a₀) * a₁ * (1 - a₂) * ‖a₀ • v₀ + (a₁ - 1) • v₁ + a₂ • v₂‖ ^ 2 +
    a₀ * a₁ * (1 - a₂) * ‖(a₀ - 1) • v₀ + (a₁ - 1) • v₁ + a₂ • v₂‖ ^ 2 +
    (1 - a₀) * (1 - a₁) * a₂ * ‖a₀ • v₀ + a₁ • v₁ + (a₂ - 1) • v₂‖ ^ 2 +
    a₀ * (1 - a₁) * a₂ * ‖(a₀ - 1) • v₀ + a₁ • v₁ + (a₂ - 1) • v₂‖ ^ 2 +
    (1 - a₀) * a₁ * a₂ * ‖a₀ • v₀ + (a₁ - 1) • v₁ + (a₂ - 1) • v₂‖ ^ 2 +
    a₀ * a₁ * a₂ * ‖(a₀ - 1) • v₀ + (a₁ - 1) • v₁ + (a₂ - 1) • v₂‖ ^ 2 =
    a₀ * (1 - a₀) * ‖v₀‖ ^ 2 + a₁ * (1 - a₁) * ‖v₁‖ ^ 2 + a₂ * (1 - a₂) * ‖v₂‖ ^ 2 := by
  have hexp : ∀ c₀ c₁ c₂ : ℝ,
      ‖c₀ • v₀ + c₁ • v₁ + c₂ • v₂‖ ^ 2 =
        c₀ ^ 2 * ‖v₀‖ ^ 2 + c₁ ^ 2 * ‖v₁‖ ^ 2 + c₂ ^ 2 * ‖v₂‖ ^ 2 +
        2 * c₀ * c₁ * @inner ℝ (Euc 3) _ v₀ v₁ +
        2 * c₀ * c₂ * @inner ℝ (Euc 3) _ v₀ v₂ +
        2 * c₁ * c₂ * @inner ℝ (Euc 3) _ v₁ v₂ := by
    intro c₀ c₁ c₂
    rw [norm_sq_euc3_eq_inner]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, ← norm_sq_euc3_eq_inner]
    have h10 : @inner ℝ (Euc 3) _ v₁ v₀ = @inner ℝ (Euc 3) _ v₀ v₁ := real_inner_comm _ _
    have h20 : @inner ℝ (Euc 3) _ v₂ v₀ = @inner ℝ (Euc 3) _ v₀ v₂ := real_inner_comm _ _
    have h21 : @inner ℝ (Euc 3) _ v₂ v₁ = @inner ℝ (Euc 3) _ v₁ v₂ := real_inner_comm _ _
    rw [h10, h20, h21]
    ring
  simp only [hexp]
  ring

/-- 4-point variance identity for 2 vectors. -/
private theorem bernoulli_norm_sq_avg_2 (v₀ v₁ : Euc 3) (a₀ a₁ : ℝ) :
    (1 - a₀) * (1 - a₁) * ‖a₀ • v₀ + a₁ • v₁‖ ^ 2 +
    a₀ * (1 - a₁) * ‖(a₀ - 1) • v₀ + a₁ • v₁‖ ^ 2 +
    (1 - a₀) * a₁ * ‖a₀ • v₀ + (a₁ - 1) • v₁‖ ^ 2 +
    a₀ * a₁ * ‖(a₀ - 1) • v₀ + (a₁ - 1) • v₁‖ ^ 2 =
    a₀ * (1 - a₀) * ‖v₀‖ ^ 2 + a₁ * (1 - a₁) * ‖v₁‖ ^ 2 := by
  have h := bernoulli_norm_sq_avg_3 v₀ v₁ 0 a₀ a₁ 0
  simpa using h

/-- Lattice closure lemmas for `latticeSet T`. -/
private theorem zero_mem_latticeSet {n : ℕ} (T : Euc n →ₗ[ℝ] Euc n) :
    (0 : Euc n) ∈ latticeSet T :=
  ⟨0, by simp [intVec_zero]⟩

private theorem add_mem_latticeSet {n : ℕ} {T : Euc n →ₗ[ℝ] Euc n} {x y : Euc n}
    (hx : x ∈ latticeSet T) (hy : y ∈ latticeSet T) : x + y ∈ latticeSet T := by
  rcases hx with ⟨z₁, rfl⟩
  rcases hy with ⟨z₂, rfl⟩
  exact ⟨z₁ + z₂, by dsimp only; rw [intVec_add, map_add]⟩

private theorem sub_mem_latticeSet {n : ℕ} {T : Euc n →ₗ[ℝ] Euc n} {x y : Euc n}
    (hx : x ∈ latticeSet T) (hy : y ∈ latticeSet T) : x - y ∈ latticeSet T := by
  rcases hx with ⟨z₁, rfl⟩
  rcases hy with ⟨z₂, rfl⟩
  exact ⟨z₁ - z₂, by dsimp only; rw [intVec_sub, map_sub]⟩

private theorem neg_mem_latticeSet {n : ℕ} {T : Euc n →ₗ[ℝ] Euc n} {x : Euc n}
    (hx : x ∈ latticeSet T) : -x ∈ latticeSet T := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨-z, by dsimp only; rw [intVec_neg, map_neg]⟩

private theorem zsmul_mem_latticeSet {n : ℕ} {T : Euc n →ₗ[ℝ] Euc n} {x : Euc n}
    (k : ℤ) (hx : x ∈ latticeSet T) : (k : ℝ) • x ∈ latticeSet T := by
  rcases hx with ⟨z, rfl⟩
  refine ⟨fun i => k * z i, ?_⟩
  dsimp only
  have heq : intVec n (fun i => k * z i) = (k : ℝ) • intVec n z := by
    ext i; simp [intVec]
  rw [heq, map_smul]

private theorem bijective_of_det_ne_zero {n : ℕ} (T : Euc n →ₗ[ℝ] Euc n) (hT : LinearMap.det T ≠ 0) :
    Function.Bijective T := by
  have hunit : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hT)
  rcases hunit with ⟨u, hu⟩
  have hleft : Function.LeftInverse u.inv T := fun x => by
    have h := congrArg (fun f : Euc n →ₗ[ℝ] Euc n => f x) u.inv_val
    simpa [hu] using h
  have hright : Function.RightInverse u.inv T := fun x => by
    have h := congrArg (fun f : Euc n →ₗ[ℝ] Euc n => f x) u.val_inv
    simpa [hu] using h
  exact ⟨hleft.injective, hright.surjective⟩

/-- If two invertible linear maps `T, B : Euc 3 →ₗ[ℝ] Euc 3` generate the exact same lattice
`latticeSet T = latticeSet B`, then `|det T| = |det B|` (unimodularity of lattice basis change). -/
theorem abs_det_eq_of_latticeSet_eq (T B : Euc 3 →ₗ[ℝ] Euc 3)
    (hT : LinearMap.det T ≠ 0) (hB : LinearMap.det B ≠ 0)
    (heq : latticeSet T = latticeSet B) :
    |LinearMap.det T| = |LinearMap.det B| := by
  have hT_bij : Function.Bijective T := bijective_of_det_ne_zero T hT
  have hB_bij : Function.Bijective B := bijective_of_det_ne_zero B hB
  let eT : Euc 3 ≃ₗ[ℝ] Euc 3 := LinearEquiv.ofBijective T hT_bij
  let eB : Euc 3 ≃ₗ[ℝ] Euc 3 := LinearEquiv.ofBijective B hB_bij
  let U : Euc 3 →ₗ[ℝ] Euc 3 := eT.symm.toLinearMap.comp B
  let V : Euc 3 →ₗ[ℝ] Euc 3 := eB.symm.toLinearMap.comp T
  have hUV : U.comp V = LinearMap.id := by
    ext x
    simp [U, V, eT, eB]
  have hsingle_int : ∀ j : Fin 3, intVec 3 (Pi.single j 1) = EuclideanSpace.single j (1 : ℝ) := by
    intro j; ext i
    by_cases hij : i = j
    · subst hij; simp [intVec]
    · simp [intVec, Pi.single_apply, hij]
  -- Every standard basis vector maps under U to an integer vector.
  have hU_int : ∀ j : Fin 3, ∃ z : Fin 3 → ℤ, U (EuclideanSpace.single j 1) = intVec 3 z := by
    intro j
    have hmem : B (EuclideanSpace.single j 1) ∈ latticeSet T := by
      rw [heq]
      exact ⟨Pi.single j 1, by dsimp only; rw [hsingle_int]⟩
    rcases hmem with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    dsimp [U]
    rw [← hz]
    exact eT.symm_apply_apply _
  have hV_int : ∀ j : Fin 3, ∃ z : Fin 3 → ℤ, V (EuclideanSpace.single j 1) = intVec 3 z := by
    intro j
    have hmem : T (EuclideanSpace.single j 1) ∈ latticeSet B := by
      rw [← heq]
      exact ⟨Pi.single j 1, by dsimp only; rw [hsingle_int]⟩
    rcases hmem with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    dsimp [V]
    rw [← hz]
    exact eB.symm_apply_apply _
  choose zU hzU using hU_int
  choose zV hzV using hV_int
  let MU : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => zU j i
  let MV : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => zV j i
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb_single : ∀ j : Fin 3, b j = EuclideanSpace.single j 1 := fun j => by
    ext k; simp [b, EuclideanSpace.basisFun_apply]
  have hMU_eq : LinearMap.toMatrix b b U = MU.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_single, hzU]
    simp [b, MU, intVec, EuclideanSpace.basisFun_repr]
  have hMV_eq : LinearMap.toMatrix b b V = MV.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_single, hzV]
    simp [b, MV, intVec, EuclideanSpace.basisFun_repr]
  have hdetU : LinearMap.det U = (MU.det : ℝ) := by
    rw [← LinearMap.det_toMatrix b, hMU_eq]
    exact (RingHom.map_det (Int.castRingHom ℝ) MU).symm
  have hdetV : LinearMap.det V = (MV.det : ℝ) := by
    rw [← LinearMap.det_toMatrix b, hMV_eq]
    exact (RingHom.map_det (Int.castRingHom ℝ) MV).symm
  have hdet_mul_one : LinearMap.det U * LinearMap.det V = 1 := by
    rw [← LinearMap.det_comp, hUV, LinearMap.det_id]
  have hint_prod : MU.det * MV.det = 1 := by
    have hcast : ((MU.det * MV.det : ℤ) : ℝ) = 1 := by
      rw [Int.cast_mul, ← hdetU, ← hdetV]; exact hdet_mul_one
    exact_mod_cast hcast
  have habs_detU : |LinearMap.det U| = 1 := by
    rw [hdetU]
    have h1 : MU.det = 1 ∨ MU.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hint_prod |>.imp And.left And.left
    rcases h1 with h | h <;> simp [h]
  have hcomp : T.comp U = B := by
    ext x
    simp [U, eT]
  have hdetB : LinearMap.det B = LinearMap.det T * LinearMap.det U := by
    rw [← hcomp, LinearMap.det_comp]
  rw [hdetB, abs_mul, habs_detU, mul_one]

/-- **Minkowski Reduction & 3D Lattice Covolume Lower Bound (Gauss 1831)**:
Every invertible 3D lattice `latticeSet T` which is a unit-sphere packing has `4 * √2 ≤ |det T|`. -/
theorem gauss_3d_covolume_ge (T : Euc 3 →ₗ[ℝ] Euc 3) (hdet : LinearMap.det T ≠ 0)
    (hpack : IsPacking (latticeSet T)) :
    4 * √2 ≤ |LinearMap.det T| := by
  classical
  have hT_bij : Function.Bijective T := bijective_of_det_ne_zero T hdet
  let eT : Euc 3 ≃ₗ[ℝ] Euc 3 := LinearEquiv.ofBijective T hT_bij
  -- Step 1: Choose shortest nonzero vector v₀ ∈ latticeSet T.
  let e₀ : Euc 3 := T (intVec 3 (Pi.single 0 1))
  have he₀_mem : e₀ ∈ latticeSet T := ⟨Pi.single 0 1, rfl⟩
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := hT_bij.1 (h.trans (map_zero T).symm)
    have h1 := congrArg (fun v : Euc 3 => v 0) h0
    simp [intVec] at h1
  let S₀_set : Set (Euc 3) := (latticeSet T ∩ Metric.closedBall 0 ‖e₀‖) \ {0}
  have hS₀_fin : S₀_set.Finite := (hpack.finite_inter_closedBall (by omega) ‖e₀‖).sdiff
  let S₀ : Finset (Euc 3) := hS₀_fin.toFinset
  have he₀_S₀ : e₀ ∈ S₀ := by
    rw [hS₀_fin.mem_toFinset]
    exact ⟨⟨he₀_mem, by simp [Metric.mem_closedBall]⟩, he₀_ne⟩
  obtain ⟨v₀, hv₀_S₀, hv₀_min⟩ := S₀.exists_min_image (fun v => ‖v‖ ^ 2) ⟨e₀, he₀_S₀⟩
  have hv₀_mem : v₀ ∈ latticeSet T := (hS₀_fin.mem_toFinset.mp hv₀_S₀).1.1
  have hv₀_ne : v₀ ≠ 0 := (hS₀_fin.mem_toFinset.mp hv₀_S₀).2
  have hv₀_opt : ∀ w ∈ latticeSet T, w ≠ 0 → ‖v₀‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w hw hne
    by_cases hle : ‖w‖ ≤ ‖e₀‖
    · exact hv₀_min w (hS₀_fin.mem_toFinset.mpr ⟨⟨hw, by simpa [Metric.mem_closedBall] using hle⟩, hne⟩)
    · push Not at hle
      have h1 : ‖v₀‖ ^ 2 ≤ ‖e₀‖ ^ 2 := hv₀_min e₀ he₀_S₀
      have h2 : ‖e₀‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith only [hle, norm_nonneg e₀, norm_nonneg w]
      linarith only [h1, h2]
  -- Helper: any vector in Euc 3 is an ℝ-linear combination of intVec 3 (Pi.single j 1).
  have hdecomp_int : ∀ y : Euc 3, y = ∑ j : Fin 3, y j • intVec 3 (Pi.single j 1) := by
    intro y; ext i; fin_cases i <;> simp [Fin.sum_univ_three, intVec]
  -- Step 2: Choose shortest vector v₁ ∈ latticeSet T outside ℝ ∙ v₀.
  let L₁ : Submodule ℝ (Euc 3) := Submodule.span ℝ {v₀}
  have hex_w₁ : ∃ w ∈ latticeSet T, w ∉ L₁ := by
    by_contra hall
    push Not at hall
    have hspan_top : (⊤ : Submodule ℝ (Euc 3)) ≤ L₁ := by
      intro x _
      have hx : x = T (eT.symm x) := (eT.apply_symm_apply x).symm
      rw [hx, hdecomp_int (eT.symm x), map_sum]
      refine Submodule.sum_mem L₁ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem L₁ _ (hall _ ⟨Pi.single j 1, rfl⟩)
    have hrank_top : Module.finrank ℝ (Euc 3) ≤ Module.finrank ℝ L₁ :=
      Submodule.finrank_mono hspan_top |>.trans_eq' (by simp [finrank_top])
    have hrank_L₁ : Module.finrank ℝ L₁ ≤ 1 := by
      calc Module.finrank ℝ L₁ ≤ ({v₀} : Set (Euc 3)).toFinset.card := finrank_span_le_card _
        _ = 1 := by simp
    have hrank3 : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨w₁, hw₁_mem, hw₁_not⟩ := hex_w₁
  let S₁_set : Set (Euc 3) := (latticeSet T ∩ Metric.closedBall 0 ‖w₁‖) \ (L₁ : Set (Euc 3))
  have hS₁_fin : S₁_set.Finite := (hpack.finite_inter_closedBall (by omega) ‖w₁‖).sdiff
  let S₁ : Finset (Euc 3) := hS₁_fin.toFinset
  have hw₁_S₁ : w₁ ∈ S₁ := by
    rw [hS₁_fin.mem_toFinset]
    exact ⟨⟨hw₁_mem, by simp [Metric.mem_closedBall]⟩, hw₁_not⟩
  obtain ⟨v₁, hv₁_S₁, hv₁_min⟩ := S₁.exists_min_image (fun v => ‖v‖ ^ 2) ⟨w₁, hw₁_S₁⟩
  have hv₁_mem : v₁ ∈ latticeSet T := (hS₁_fin.mem_toFinset.mp hv₁_S₁).1.1
  have hv₁_not : v₁ ∉ L₁ := (hS₁_fin.mem_toFinset.mp hv₁_S₁).2
  have hv₁_ne : v₁ ≠ 0 := fun h => hv₁_not (h ▸ L₁.zero_mem)
  have hv₁_opt : ∀ w ∈ latticeSet T, w ∉ L₁ → ‖v₁‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w hw hnot
    by_cases hle : ‖w‖ ≤ ‖w₁‖
    · exact hv₁_min w (hS₁_fin.mem_toFinset.mpr ⟨⟨hw, by simpa [Metric.mem_closedBall] using hle⟩, hnot⟩)
    · push Not at hle
      have h1 : ‖v₁‖ ^ 2 ≤ ‖w₁‖ ^ 2 := hv₁_min w₁ hw₁_S₁
      have h2 : ‖w₁‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith only [hle, norm_nonneg w₁, norm_nonneg w]
      linarith only [h1, h2]
  -- Step 3: Choose shortest vector v₂ ∈ latticeSet T outside span ℝ {v₀, v₁}.
  let L₂ : Submodule ℝ (Euc 3) := Submodule.span ℝ {v₀, v₁}
  have hex_w₂ : ∃ w ∈ latticeSet T, w ∉ L₂ := by
    by_contra hall
    push Not at hall
    have hspan_top : (⊤ : Submodule ℝ (Euc 3)) ≤ L₂ := by
      intro x _
      have hx : x = T (eT.symm x) := (eT.apply_symm_apply x).symm
      rw [hx, hdecomp_int (eT.symm x), map_sum]
      refine Submodule.sum_mem L₂ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem L₂ _ (hall _ ⟨Pi.single j 1, rfl⟩)
    have hrank_top : Module.finrank ℝ (Euc 3) ≤ Module.finrank ℝ L₂ :=
      Submodule.finrank_mono hspan_top |>.trans_eq' (by simp [finrank_top])
    have hrank_L₂ : Module.finrank ℝ L₂ ≤ 2 := by
      calc Module.finrank ℝ L₂ ≤ ({v₀, v₁} : Set (Euc 3)).toFinset.card := finrank_span_le_card _
        _ ≤ 2 := by
          have : ({v₀, v₁} : Finset (Euc 3)).card ≤ 2 := Finset.card_le_two
          simpa using this
    have hrank3 : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨w₂, hw₂_mem, hw₂_not⟩ := hex_w₂
  let S₂_set : Set (Euc 3) := (latticeSet T ∩ Metric.closedBall 0 ‖w₂‖) \ (L₂ : Set (Euc 3))
  have hS₂_fin : S₂_set.Finite := (hpack.finite_inter_closedBall (by omega) ‖w₂‖).sdiff
  let S₂ : Finset (Euc 3) := hS₂_fin.toFinset
  have hw₂_S₂ : w₂ ∈ S₂ := by
    rw [hS₂_fin.mem_toFinset]
    exact ⟨⟨hw₂_mem, by simp [Metric.mem_closedBall]⟩, hw₂_not⟩
  obtain ⟨v₂, hv₂_S₂, hv₂_min⟩ := S₂.exists_min_image (fun v => ‖v‖ ^ 2) ⟨w₂, hw₂_S₂⟩
  have hv₂_mem : v₂ ∈ latticeSet T := (hS₂_fin.mem_toFinset.mp hv₂_S₂).1.1
  have hv₂_not : v₂ ∉ L₂ := (hS₂_fin.mem_toFinset.mp hv₂_S₂).2
  have hv₂_opt : ∀ w ∈ latticeSet T, w ∉ L₂ → ‖v₂‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w hw hnot
    by_cases hle : ‖w‖ ≤ ‖w₂‖
    · exact hv₂_min w (hS₂_fin.mem_toFinset.mpr ⟨⟨hw, by simpa [Metric.mem_closedBall] using hle⟩, hnot⟩)
    · push Not at hle
      have h1 : ‖v₂‖ ^ 2 ≤ ‖w₂‖ ^ 2 := hv₂_min w₂ hw₂_S₂
      have h2 : ‖w₂‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith only [hle, norm_nonneg w₂, norm_nonneg w]
      linarith only [h1, h2]
  -- Step 4: Linear independence and bijectivity of B = basisMap3 ![v₀, v₁, v₂].
  let v : Fin 3 → Euc 3 := ![v₀, v₁, v₂]
  let B : Euc 3 →ₗ[ℝ] Euc 3 := basisMap3 v
  have hv_indep : ∀ c₀ c₁ c₂ : ℝ, c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hlin
    have hc₂ : c₂ = 0 := by
      by_contra hne
      have hv2_in : v₂ ∈ L₂ := by
        have heq : v₂ = (-c₀ / c₂) • v₀ + (-c₁ / c₂) • v₁ := by
          have h1 : c₂ • v₂ = (-c₀) • v₀ + (-c₁) • v₁ := by
            have := eq_neg_of_add_eq_zero_right hlin
            rw [this]; simp only [neg_smul]; abel
          have h2 := congrArg (fun u : Euc 3 => c₂⁻¹ • u) h1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
          simpa [div_eq_inv_mul] using h2
        rw [heq]
        exact L₂.add_mem (L₂.smul_mem _ (Submodule.subset_span (by simp)))
          (L₂.smul_mem _ (Submodule.subset_span (by simp)))
      exact hv₂_not hv2_in
    subst hc₂
    simp only [zero_smul, add_zero] at hlin
    have hc₁ : c₁ = 0 := by
      by_contra hne
      have hv1_in : v₁ ∈ L₁ := by
        have heq : v₁ = (-c₀ / c₁) • v₀ := by
          have h1 : c₁ • v₁ = (-c₀) • v₀ := by
            have := eq_neg_of_add_eq_zero_right hlin
            rw [this]; simp [neg_smul]
          have h2 := congrArg (fun u : Euc 3 => c₁⁻¹ • u) h1
          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
          simpa [div_eq_inv_mul] using h2
        rw [heq]
        exact L₁.smul_mem _ (Submodule.subset_span (by simp))
      exact hv₁_not hv1_in
    subst hc₁
    simp only [zero_smul, add_zero] at hlin
    have hc₀ : c₀ = 0 := (smul_eq_zero.mp hlin).resolve_right hv₀_ne
    exact ⟨hc₀, rfl, rfl⟩
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : x 0 • v₀ + x 1 • v₁ + x 2 • v₂ = 0 := hx
    obtain ⟨h0, h1, h2⟩ := hv_indep (x 0) (x 1) (x 2) h0
    ext i
    fin_cases i <;> assumption
  have hB_bij : Function.Bijective B := ⟨hB_inj, LinearMap.injective_iff_surjective.mp hB_inj⟩
  have hB_det_ne : LinearMap.det B ≠ 0 := by
    let eB : Euc 3 ≃ₗ[ℝ] Euc 3 := LinearEquiv.ofBijective B hB_bij
    have hmul : LinearMap.det B * LinearMap.det eB.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : B.comp eB.symm.toLinearMap = LinearMap.id := by
        ext x; simp [eB]
      rw [hcomp, LinearMap.det_id]
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  -- Step 5: Basic norm orderings 4 ≤ ‖v₀‖² ≤ ‖v₁‖² ≤ ‖v₂‖².
  have ha_ge4 : 4 ≤ ‖v₀‖ ^ 2 := by
    have hdist := hpack v₀ hv₀_mem 0 (zero_mem_latticeSet T) hv₀_ne
    rw [dist_zero_right] at hdist
    nlinarith
  have ha_pos : 0 < ‖v₀‖ ^ 2 := by linarith
  have hab : ‖v₀‖ ^ 2 ≤ ‖v₁‖ ^ 2 := hv₀_opt v₁ hv₁_mem hv₁_ne
  have hbc : ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2 := by
    refine hv₁_opt v₂ hv₂_mem fun h => hv₂_not ?_
    exact Submodule.span_mono (by simp) h
  -- Step 6: Prove latticeSet T = latticeSet B via our 8-point Bernoulli convexity identity!
  have hlat_eq : latticeSet T = latticeSet B := by
    apply Set.Subset.antisymm
    · intro w hw
      obtain ⟨x, hx⟩ := hB_bij.2 w
      let z : Fin 3 → ℤ := fun i => ⌊x i⌋
      let a₀ : ℝ := x 0 - (z 0 : ℝ)
      let a₁ : ℝ := x 1 - (z 1 : ℝ)
      let a₂ : ℝ := x 2 - (z 2 : ℝ)
      have ha₀_mem : a₀ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (by linarith [Int.lt_floor_add_one (x 0)])⟩
      have ha₁_mem : a₁ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (by linarith [Int.lt_floor_add_one (x 1)])⟩
      have ha₂_mem : a₂ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (by linarith [Int.lt_floor_add_one (x 2)])⟩
      let w' : Euc 3 := a₀ • v₀ + a₁ • v₁ + a₂ • v₂
      have hw'_mem : w' ∈ latticeSet T := by
        have hdecomp : w' = w - ((z 0 : ℝ) • v₀ + (z 1 : ℝ) • v₁ + (z 2 : ℝ) • v₂) := by
          rw [← hx]
          change a₀ • v₀ + a₁ • v₁ + a₂ • v₂ =
            (x 0 • v₀ + x 1 • v₁ + x 2 • v₂) - ((z 0 : ℝ) • v₀ + (z 1 : ℝ) • v₁ + (z 2 : ℝ) • v₂)
          dsimp [a₀, a₁, a₂]
          simp only [sub_smul]
          abel
        rw [hdecomp]
        exact sub_mem_latticeSet hw (add_mem_latticeSet
          (add_mem_latticeSet (zsmul_mem_latticeSet (z 0) hv₀_mem) (zsmul_mem_latticeSet (z 1) hv₁_mem))
          (zsmul_mem_latticeSet (z 2) hv₂_mem))
      -- Helper: any integer shift of w' stays in latticeSet T.
      have hshift_mem : ∀ k₀ k₁ k₂ : ℤ,
          (a₀ - (k₀ : ℝ)) • v₀ + (a₁ - (k₁ : ℝ)) • v₁ + (a₂ - (k₂ : ℝ)) • v₂ ∈ latticeSet T := by
        intro k₀ k₁ k₂
        have heq : (a₀ - (k₀ : ℝ)) • v₀ + (a₁ - (k₁ : ℝ)) • v₁ + (a₂ - (k₂ : ℝ)) • v₂ =
            w' - ((k₀ : ℝ) • v₀ + (k₁ : ℝ) • v₁ + (k₂ : ℝ) • v₂) := by
          dsimp [w']; simp only [sub_smul]; abel
        rw [heq]
        exact sub_mem_latticeSet hw'_mem (add_mem_latticeSet
          (add_mem_latticeSet (zsmul_mem_latticeSet k₀ hv₀_mem) (zsmul_mem_latticeSet k₁ hv₁_mem))
          (zsmul_mem_latticeSet k₂ hv₂_mem))
      -- Helper: any linear combination with nonzero v₂-coeff lies outside L₂.
      have hnot_L₂ : ∀ c₀ c₁ c₂ : ℝ, c₂ ≠ 0 → c₀ • v₀ + c₁ • v₁ + c₂ • v₂ ∉ L₂ := by
        intro c₀ c₁ c₂ hc₂ hmem
        rw [Submodule.mem_span_pair] at hmem
        rcases hmem with ⟨r₀, r₁, hr⟩
        have hzero : (c₀ - r₀) • v₀ + (c₁ - r₁) • v₁ + c₂ • v₂ = 0 := by
          have h1 : (c₀ - r₀) • v₀ + (c₁ - r₁) • v₁ + c₂ • v₂ =
              (c₀ • v₀ + c₁ • v₁ + c₂ • v₂) - (r₀ • v₀ + r₁ • v₁) := by
            simp only [sub_smul]; abel
          rw [h1, hr, sub_self]
        exact hc₂ (hv_indep _ _ _ hzero).2.2
      -- First prove a₂ = 0 via the 8-point Bernoulli identity!
      have ha₂_zero : a₂ = 0 := by
        by_contra hne
        have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂_mem.1 (Ne.symm hne)
        have hge : ∀ k₀ k₁ k₂ : ℤ, k₂ = 0 ∨ k₂ = 1 →
            ‖v₂‖ ^ 2 ≤ ‖(a₀ - (k₀ : ℝ)) • v₀ + (a₁ - (k₁ : ℝ)) • v₁ + (a₂ - (k₂ : ℝ)) • v₂‖ ^ 2 := by
          intro k₀ k₁ k₂ hk₂
          refine hv₂_opt _ (hshift_mem k₀ k₁ k₂) (hnot_L₂ _ _ _ ?_)
          rcases hk₂ with rfl | rfl
          · simp only [Int.cast_zero, sub_zero]; exact ne_of_gt ha₂_pos
          · simp only [Int.cast_one]; exact sub_ne_zero.mpr (ne_of_lt ha₂_mem.2)
        have h000 : ‖v₂‖ ^ 2 ≤ ‖a₀ • v₀ + a₁ • v₁ + a₂ • v₂‖ ^ 2 := by
          simpa using hge 0 0 0 (Or.inl rfl)
        have h100 : ‖v₂‖ ^ 2 ≤ ‖(a₀ - 1) • v₀ + a₁ • v₁ + a₂ • v₂‖ ^ 2 := by
          simpa using hge 1 0 0 (Or.inl rfl)
        have h010 : ‖v₂‖ ^ 2 ≤ ‖a₀ • v₀ + (a₁ - 1) • v₁ + a₂ • v₂‖ ^ 2 := by
          simpa using hge 0 1 0 (Or.inl rfl)
        have h110 : ‖v₂‖ ^ 2 ≤ ‖(a₀ - 1) • v₀ + (a₁ - 1) • v₁ + a₂ • v₂‖ ^ 2 := by
          simpa using hge 1 1 0 (Or.inl rfl)
        have h001 : ‖v₂‖ ^ 2 ≤ ‖a₀ • v₀ + a₁ • v₁ + (a₂ - 1) • v₂‖ ^ 2 := by
          simpa using hge 0 0 1 (Or.inr rfl)
        have h101 : ‖v₂‖ ^ 2 ≤ ‖(a₀ - 1) • v₀ + a₁ • v₁ + (a₂ - 1) • v₂‖ ^ 2 := by
          simpa using hge 1 0 1 (Or.inr rfl)
        have h011 : ‖v₂‖ ^ 2 ≤ ‖a₀ • v₀ + (a₁ - 1) • v₁ + (a₂ - 1) • v₂‖ ^ 2 := by
          simpa using hge 0 1 1 (Or.inr rfl)
        have h111 : ‖v₂‖ ^ 2 ≤ ‖(a₀ - 1) • v₀ + (a₁ - 1) • v₁ + (a₂ - 1) • v₂‖ ^ 2 := by
          simpa using hge 1 1 1 (Or.inr rfl)
        have h1a₀ : 0 ≤ 1 - a₀ := by linarith only [ha₀_mem.2]
        have h1a₁ : 0 ≤ 1 - a₁ := by linarith only [ha₁_mem.2]
        have h1a₂ : 0 ≤ 1 - a₂ := by linarith only [ha₂_mem.2]
        have havg := bernoulli_norm_sq_avg_3 v₀ v₁ v₂ a₀ a₁ a₂
        have hlb : ‖v₂‖ ^ 2 ≤
            a₀ * (1 - a₀) * ‖v₀‖ ^ 2 + a₁ * (1 - a₁) * ‖v₁‖ ^ 2 + a₂ * (1 - a₂) * ‖v₂‖ ^ 2 := by
          rw [← havg]
          have hsum_w :
              (1 - a₀) * (1 - a₁) * (1 - a₂) * ‖v₂‖ ^ 2 +
              a₀ * (1 - a₁) * (1 - a₂) * ‖v₂‖ ^ 2 +
              (1 - a₀) * a₁ * (1 - a₂) * ‖v₂‖ ^ 2 +
              a₀ * a₁ * (1 - a₂) * ‖v₂‖ ^ 2 +
              (1 - a₀) * (1 - a₁) * a₂ * ‖v₂‖ ^ 2 +
              a₀ * (1 - a₁) * a₂ * ‖v₂‖ ^ 2 +
              (1 - a₀) * a₁ * a₂ * ‖v₂‖ ^ 2 +
              a₀ * a₁ * a₂ * ‖v₂‖ ^ 2 = ‖v₂‖ ^ 2 := by ring
          rw [← hsum_w]
          have ha0 := ha₀_mem.1; have ha1 := ha₁_mem.1; have ha2 := ha₂_mem.1
          gcongr
        have hp₀ : a₀ * (1 - a₀) ≤ 1 / 4 := by nlinarith only [sq_nonneg (a₀ - 1 / 2)]
        have hp₁ : a₁ * (1 - a₁) ≤ 1 / 4 := by nlinarith only [sq_nonneg (a₁ - 1 / 2)]
        have hp₂ : a₂ * (1 - a₂) ≤ 1 / 4 := by nlinarith only [sq_nonneg (a₂ - 1 / 2)]
        have hub : a₀ * (1 - a₀) * ‖v₀‖ ^ 2 + a₁ * (1 - a₁) * ‖v₁‖ ^ 2 + a₂ * (1 - a₂) * ‖v₂‖ ^ 2 ≤
            (3 / 4 : ℝ) * ‖v₂‖ ^ 2 := by
          have h1 : a₀ * (1 - a₀) * ‖v₀‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
            mul_le_mul hp₀ (le_trans hab hbc) (sq_nonneg _) (by norm_num)
          have h2 : a₁ * (1 - a₁) * ‖v₁‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
            mul_le_mul hp₁ hbc (sq_nonneg _) (by norm_num)
          have h3 : a₂ * (1 - a₂) * ‖v₂‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hp₂ (sq_nonneg _)
          linarith only [h1, h2, h3]
        linarith only [hlb, hub, ha_pos, hab, hbc]
      -- Next prove a₁ = 0 via the 4-point Bernoulli identity!
      have hnot_L₁ : ∀ c₀ c₁ : ℝ, c₁ ≠ 0 → c₀ • v₀ + c₁ • v₁ ∉ L₁ := by
        intro c₀ c₁ hc₁ hmem
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨r₀, hr⟩
        have hzero : (c₀ - r₀) • v₀ + c₁ • v₁ + (0 : ℝ) • v₂ = 0 := by
          have h1 : (c₀ - r₀) • v₀ + c₁ • v₁ + (0 : ℝ) • v₂ = (c₀ • v₀ + c₁ • v₁) - r₀ • v₀ := by
            simp only [sub_smul, zero_smul, add_zero]; abel
          rw [h1, hr, sub_self]
        exact hc₁ (hv_indep _ _ _ hzero).2.1
      have ha₁_zero : a₁ = 0 := by
        by_contra hne
        have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁_mem.1 (Ne.symm hne)
        have hge : ∀ k₀ k₁ : ℤ, k₁ = 0 ∨ k₁ = 1 →
            ‖v₁‖ ^ 2 ≤ ‖(a₀ - (k₀ : ℝ)) • v₀ + (a₁ - (k₁ : ℝ)) • v₁‖ ^ 2 := by
          intro k₀ k₁ hk₁
          have hmem : (a₀ - (k₀ : ℝ)) • v₀ + (a₁ - (k₁ : ℝ)) • v₁ ∈ latticeSet T := by
            simpa [ha₂_zero] using hshift_mem k₀ k₁ 0
          refine hv₁_opt _ hmem (hnot_L₁ _ _ ?_)
          rcases hk₁ with rfl | rfl
          · simp only [Int.cast_zero, sub_zero]; exact ne_of_gt ha₁_pos
          · simp only [Int.cast_one]; exact sub_ne_zero.mpr (ne_of_lt ha₁_mem.2)
        have h00 : ‖v₁‖ ^ 2 ≤ ‖a₀ • v₀ + a₁ • v₁‖ ^ 2 := by simpa using hge 0 0 (Or.inl rfl)
        have h10 : ‖v₁‖ ^ 2 ≤ ‖(a₀ - 1) • v₀ + a₁ • v₁‖ ^ 2 := by simpa using hge 1 0 (Or.inl rfl)
        have h01 : ‖v₁‖ ^ 2 ≤ ‖a₀ • v₀ + (a₁ - 1) • v₁‖ ^ 2 := by simpa using hge 0 1 (Or.inr rfl)
        have h11 : ‖v₁‖ ^ 2 ≤ ‖(a₀ - 1) • v₀ + (a₁ - 1) • v₁‖ ^ 2 := by simpa using hge 1 1 (Or.inr rfl)
        have h1a₀ : 0 ≤ 1 - a₀ := by linarith only [ha₀_mem.2]
        have h1a₁ : 0 ≤ 1 - a₁ := by linarith only [ha₁_mem.2]
        have havg := bernoulli_norm_sq_avg_2 v₀ v₁ a₀ a₁
        have hlb : ‖v₁‖ ^ 2 ≤ a₀ * (1 - a₀) * ‖v₀‖ ^ 2 + a₁ * (1 - a₁) * ‖v₁‖ ^ 2 := by
          rw [← havg]
          have hsum_w :
              (1 - a₀) * (1 - a₁) * ‖v₁‖ ^ 2 + a₀ * (1 - a₁) * ‖v₁‖ ^ 2 +
              (1 - a₀) * a₁ * ‖v₁‖ ^ 2 + a₀ * a₁ * ‖v₁‖ ^ 2 = ‖v₁‖ ^ 2 := by ring
          rw [← hsum_w]
          have ha0 := ha₀_mem.1; have ha1 := ha₁_mem.1
          gcongr
        have hp₀ : a₀ * (1 - a₀) ≤ 1 / 4 := by nlinarith only [sq_nonneg (a₀ - 1 / 2)]
        have hp₁ : a₁ * (1 - a₁) ≤ 1 / 4 := by nlinarith only [sq_nonneg (a₁ - 1 / 2)]
        have h1 : a₀ * (1 - a₀) * ‖v₀‖ ^ 2 ≤ (1 / 4) * ‖v₁‖ ^ 2 :=
          mul_le_mul hp₀ hab (sq_nonneg _) (by norm_num)
        have h2 : a₁ * (1 - a₁) * ‖v₁‖ ^ 2 ≤ (1 / 4) * ‖v₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hp₁ (sq_nonneg _)
        linarith only [hlb, h1, h2, ha_pos, hab]
      -- Finally prove a₀ = 0!
      have ha₀_zero : a₀ = 0 := by
        by_contra hne
        have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀_mem.1 (Ne.symm hne)
        have hw'_eq : w' = a₀ • v₀ := by simp [w', ha₁_zero, ha₂_zero]
        have hw'_ne : w' ≠ 0 := by rw [hw'_eq]; exact smul_ne_zero hne hv₀_ne
        have hopt := hv₀_opt w' hw'_mem hw'_ne
        rw [hw'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha₀_pos, mul_pow] at hopt
        have hlt : a₀ ^ 2 < 1 := by nlinarith only [ha₀_pos, ha₀_mem.2]
        nlinarith only [hopt, hlt, ha_pos]
      -- Therefore x = intVec 3 z, so w = B (intVec 3 z) ∈ latticeSet B!
      refine ⟨z, ?_⟩
      dsimp only
      rw [← hx]
      congr 1
      ext i
      fin_cases i
      · change (z 0 : ℝ) = x 0; linarith only [ha₀_zero]
      · change (z 1 : ℝ) = x 1; linarith only [ha₁_zero]
      · change (z 2 : ℝ) = x 2; linarith only [ha₂_zero]
    · rintro _ ⟨z, rfl⟩
      dsimp only
      rw [basisMap3_intVec]
      exact add_mem_latticeSet
        (add_mem_latticeSet (zsmul_mem_latticeSet (z 0) hv₀_mem) (zsmul_mem_latticeSet (z 1) hv₁_mem))
        (zsmul_mem_latticeSet (z 2) hv₂_mem)
  -- Step 7: Extract the Minkowski inner-product inequalities for (v₀, v₁, v₂).
  let a : ℝ := ‖v₀‖ ^ 2
  let b : ℝ := ‖v₁‖ ^ 2
  let c : ℝ := ‖v₂‖ ^ 2
  let x : ℝ := @inner ℝ (Euc 3) _ v₁ v₂
  let y : ℝ := @inner ℝ (Euc 3) _ v₀ v₂
  let z : ℝ := @inner ℝ (Euc 3) _ v₀ v₁
  have hnot_L₂' : ∀ c₀ c₁ : ℝ, c₀ • v₀ + c₁ • v₁ + (1 : ℝ) • v₂ ∉ L₂ := by
    intro c₀ c₁ hmem
    rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨r₀, r₁, hr⟩
    have hzero : (c₀ - r₀) • v₀ + (c₁ - r₁) • v₁ + (1 : ℝ) • v₂ = 0 := by
      have h1 : (c₀ - r₀) • v₀ + (c₁ - r₁) • v₁ + (1 : ℝ) • v₂ =
          (c₀ • v₀ + c₁ • v₁ + (1 : ℝ) • v₂) - (r₀ • v₀ + r₁ • v₁) := by
        simp only [sub_smul]; abel
      rw [h1, hr, sub_self]
    exact one_ne_zero (hv_indep _ _ _ hzero).2.2
  have hnot_L₁' : ∀ c₀ : ℝ, c₀ • v₀ + (1 : ℝ) • v₁ ∉ L₁ := by
    intro c₀ hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r₀, hr⟩
    have hzero : (c₀ - r₀) • v₀ + (1 : ℝ) • v₁ + (0 : ℝ) • v₂ = 0 := by
      have h1 : (c₀ - r₀) • v₀ + (1 : ℝ) • v₁ + (0 : ℝ) • v₂ =
          (c₀ • v₀ + (1 : ℝ) • v₁) - r₀ • v₀ := by
        simp only [sub_smul, zero_smul, add_zero]; abel
      rw [h1, hr, sub_self]
    exact one_ne_zero (hv_indep _ _ _ hzero).2.1
  have hz_ineq : 2 * |z| ≤ a := by
    have hplus : b ≤ ‖v₁ + v₀‖ ^ 2 := by
      have hmem : v₁ + v₀ ∈ latticeSet T := add_mem_latticeSet hv₁_mem hv₀_mem
      have hnot : v₁ + v₀ ∉ L₁ := by
        have : v₁ + v₀ = (1 : ℝ) • v₀ + (1 : ℝ) • v₁ := by rw [one_smul, one_smul, add_comm]
        rw [this]; exact hnot_L₁' 1
      exact hv₁_opt _ hmem hnot
    have hminus : b ≤ ‖v₁ - v₀‖ ^ 2 := by
      have hmem : v₁ - v₀ ∈ latticeSet T := sub_mem_latticeSet hv₁_mem hv₀_mem
      have hnot : v₁ - v₀ ∉ L₁ := by
        have : v₁ - v₀ = (-1 : ℝ) • v₀ + (1 : ℝ) • v₁ := by
          rw [neg_one_smul, one_smul, sub_eq_neg_add, add_comm]
        rw [this]; exact hnot_L₁' (-1)
      exact hv₁_opt _ hmem hnot
    have hp_exp : ‖v₁ + v₀‖ ^ 2 = b + 2 * z + a := by
      dsimp only [a, b, z]; rw [norm_add_sq_real, real_inner_comm v₁ v₀]
    have hm_exp : ‖v₁ - v₀‖ ^ 2 = b - 2 * z + a := by
      dsimp only [a, b, z]; rw [norm_sub_sq_real, real_inner_comm v₁ v₀]
    have h1 : -a ≤ 2 * z := by linarith only [hplus, hp_exp]
    have h2 : 2 * z ≤ a := by linarith only [hminus, hm_exp]
    have h3 : |2 * z| ≤ a := abs_le.mpr ⟨h1, h2⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    exact h3
  have hy_ineq : 2 * |y| ≤ a := by
    have hplus : c ≤ ‖v₂ + v₀‖ ^ 2 := by
      have hmem : v₂ + v₀ ∈ latticeSet T := add_mem_latticeSet hv₂_mem hv₀_mem
      have hnot : v₂ + v₀ ∉ L₂ := by
        have : v₂ + v₀ = (1 : ℝ) • v₀ + (0 : ℝ) • v₁ + (1 : ℝ) • v₂ := by
          rw [one_smul, zero_smul, add_zero, one_smul, add_comm]
        rw [this]; exact hnot_L₂' 1 0
      exact hv₂_opt _ hmem hnot
    have hminus : c ≤ ‖v₂ - v₀‖ ^ 2 := by
      have hmem : v₂ - v₀ ∈ latticeSet T := sub_mem_latticeSet hv₂_mem hv₀_mem
      have hnot : v₂ - v₀ ∉ L₂ := by
        have : v₂ - v₀ = (-1 : ℝ) • v₀ + (0 : ℝ) • v₁ + (1 : ℝ) • v₂ := by
          rw [neg_one_smul, zero_smul, add_zero, one_smul, sub_eq_neg_add, add_comm]
        rw [this]; exact hnot_L₂' (-1) 0
      exact hv₂_opt _ hmem hnot
    have hp_exp : ‖v₂ + v₀‖ ^ 2 = c + 2 * y + a := by
      dsimp only [a, c, y]; rw [norm_add_sq_real, real_inner_comm v₂ v₀]
    have hm_exp : ‖v₂ - v₀‖ ^ 2 = c - 2 * y + a := by
      dsimp only [a, c, y]; rw [norm_sub_sq_real, real_inner_comm v₂ v₀]
    have h1 : -a ≤ 2 * y := by linarith only [hplus, hp_exp]
    have h2 : 2 * y ≤ a := by linarith only [hminus, hm_exp]
    have h3 : |2 * y| ≤ a := abs_le.mpr ⟨h1, h2⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    exact h3
  have hx_ineq : 2 * |x| ≤ b := by
    have hplus : c ≤ ‖v₂ + v₁‖ ^ 2 := by
      have hmem : v₂ + v₁ ∈ latticeSet T := add_mem_latticeSet hv₂_mem hv₁_mem
      have hnot : v₂ + v₁ ∉ L₂ := by
        have : v₂ + v₁ = (0 : ℝ) • v₀ + (1 : ℝ) • v₁ + (1 : ℝ) • v₂ := by
          rw [zero_smul, zero_add, one_smul, one_smul, add_comm]
        rw [this]; exact hnot_L₂' 0 1
      exact hv₂_opt _ hmem hnot
    have hminus : c ≤ ‖v₂ - v₁‖ ^ 2 := by
      have hmem : v₂ - v₁ ∈ latticeSet T := sub_mem_latticeSet hv₂_mem hv₁_mem
      have hnot : v₂ - v₁ ∉ L₂ := by
        have : v₂ - v₁ = (0 : ℝ) • v₀ + (-1 : ℝ) • v₁ + (1 : ℝ) • v₂ := by
          rw [zero_smul, zero_add, neg_one_smul, one_smul, sub_eq_neg_add, add_comm]
        rw [this]; exact hnot_L₂' 0 (-1)
      exact hv₂_opt _ hmem hnot
    have hp_exp : ‖v₂ + v₁‖ ^ 2 = c + 2 * x + b := by
      dsimp only [b, c, x]; rw [norm_add_sq_real, real_inner_comm v₂ v₁]
    have hm_exp : ‖v₂ - v₁‖ ^ 2 = c - 2 * x + b := by
      dsimp only [b, c, x]; rw [norm_sub_sq_real, real_inner_comm v₂ v₁]
    have h1 : -b ≤ 2 * x := by linarith only [hplus, hp_exp]
    have h2 : 2 * x ≤ b := by linarith only [hminus, hm_exp]
    have h3 : |2 * x| ≤ b := abs_le.mpr ⟨h1, h2⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    exact h3
  have hcombo : ∀ ε₀ ε₁ : ℤ, (ε₀ = 1 ∨ ε₀ = -1) → (ε₁ = 1 ∨ ε₁ = -1) →
      0 ≤ a + b + 2 * (ε₀ : ℝ) * (ε₁ : ℝ) * z + 2 * (ε₀ : ℝ) * y + 2 * (ε₁ : ℝ) * x := by
    intro ε₀ ε₁ hε₀ hε₁
    have hmem : (ε₀ : ℝ) • v₀ + (ε₁ : ℝ) • v₁ + (1 : ℝ) • v₂ ∈ latticeSet T :=
      add_mem_latticeSet
        (add_mem_latticeSet (zsmul_mem_latticeSet ε₀ hv₀_mem) (zsmul_mem_latticeSet ε₁ hv₁_mem))
        (by rw [one_smul]; exact hv₂_mem)
    have hopt := hv₂_opt _ hmem (hnot_L₂' (ε₀ : ℝ) (ε₁ : ℝ))
    have hexp : ‖(ε₀ : ℝ) • v₀ + (ε₁ : ℝ) • v₁ + (1 : ℝ) • v₂‖ ^ 2 =
        (ε₀ : ℝ) ^ 2 * a + (ε₁ : ℝ) ^ 2 * b + c +
        2 * (ε₀ : ℝ) * (ε₁ : ℝ) * z + 2 * (ε₀ : ℝ) * y + 2 * (ε₁ : ℝ) * x := by
      rw [norm_sq_euc3_eq_inner]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, ← norm_sq_euc3_eq_inner]
      have h10 : @inner ℝ (Euc 3) _ v₁ v₀ = z := real_inner_comm _ _
      have h20 : @inner ℝ (Euc 3) _ v₂ v₀ = y := real_inner_comm _ _
      have h21 : @inner ℝ (Euc 3) _ v₂ v₁ = x := real_inner_comm _ _
      rw [h10, h20, h21]
      dsimp only [a, b, c, x, y, z]
      ring
    have hε₀_sq : (ε₀ : ℝ) ^ 2 = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
    have hε₁_sq : (ε₁ : ℝ) ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    rw [hexp, hε₀_sq, hε₁_sq] at hopt
    linarith only [hopt]
  have h11 : 0 ≤ a + b + 2 * z + 2 * y + 2 * x := by
    have h := hcombo 1 1 (Or.inl rfl) (Or.inl rfl); norm_num at h; linarith only [h]
  have hm1 : 0 ≤ a + b - 2 * z - 2 * y + 2 * x := by
    have h := hcombo (-1) 1 (Or.inr rfl) (Or.inl rfl); norm_num at h; linarith only [h]
  have h1m : 0 ≤ a + b - 2 * z + 2 * y - 2 * x := by
    have h := hcombo 1 (-1) (Or.inl rfl) (Or.inr rfl); norm_num at h; linarith only [h]
  have hmm : 0 ≤ a + b + 2 * z - 2 * y - 2 * x := by
    have h := hcombo (-1) (-1) (Or.inr rfl) (Or.inr rfl); norm_num at h; linarith only [h]
  -- Step 8: Apply Gram inequality and unimodularity!
  have hgram : a * b * c / 2 ≤ (LinearMap.det B) ^ 2 := by
    have hdetB_sq := det_basisMap3_sq v
    have hv0 : v 0 = v₀ := rfl
    have hv1 : v 1 = v₁ := rfl
    have hv2 : v 2 = v₂ := rfl
    rw [hv0, hv1, hv2] at hdetB_sq
    rw [hdetB_sq]
    exact gram_ge_half_of_minkowski_reduced ha_pos hab hbc hz_ineq hy_ineq hx_ineq h11 hm1 h1m hmm
  have habc_ge : 32 ≤ a * b * c / 2 := by
    have hb_ge4 : 4 ≤ b := le_trans ha_ge4 hab
    have hc_ge4 : 4 ≤ c := le_trans hb_ge4 hbc
    have hab16 : 16 ≤ a * b := by nlinarith only [ha_ge4, hb_ge4]
    have habc64 : 64 ≤ a * b * c := by nlinarith only [hab16, hc_ge4]
    linarith only [habc64]
  have habs_eq : |LinearMap.det T| = |LinearMap.det B| :=
    abs_det_eq_of_latticeSet_eq T B hdet hB_det_ne hlat_eq
  rw [habs_eq]
  have hsq_ge : (4 * √2) ^ 2 ≤ |LinearMap.det B| ^ 2 := by
    rw [sq_abs]
    have h4 : (4 * √2) ^ 2 = 32 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith only [h4, habc_ge, hgram]
  nlinarith only [hsq_ge, abs_nonneg (LinearMap.det B), Real.sqrt_nonneg 2]

/-! ### Part 4: Gauss's 3D Lattice Kepler Theorem -/

/-- **Gauss's 3D Lattice Kepler Theorem (1831)**:
Every 3-dimensional lattice sphere packing `Λ = T(ℤ^3)` (`LinearMap.det T ≠ 0`) has asymptotic
density at most `π / √18` (`≈ 0.74048`). -/
theorem gauss_3d_lattice_kepler (T : Euc 3 →ₗ[ℝ] Euc 3) (hdet : LinearMap.det T ≠ 0)
    (hpack : IsPacking (latticeSet T)) :
    upperDensity 3 (latticeSet T) ≤ Real.pi / √18 := by
  rw [upperDensity_lattice (by omega) T hdet hpack, volume_unitBall_euc3_toReal]
  have hcovol : 4 * √2 ≤ |LinearMap.det T| := gauss_3d_covolume_ge T hdet hpack
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt18_eq : √18 = 3 * √2 := by
    have h18 : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
    rw [h18, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h42_pos : 0 < 4 * √2 := by positivity
  calc (4 / 3 : ℝ) * Real.pi / |LinearMap.det T|
      ≤ (4 / 3 : ℝ) * Real.pi / (4 * √2) :=
        div_le_div_of_nonneg_left (by positivity) h42_pos hcovol
    _ = Real.pi / √18 := by
        rw [hsqrt18_eq]
        have hne : √2 ≠ 0 := ne_of_gt hsqrt2_pos
        field_simp

end

end Kepler
