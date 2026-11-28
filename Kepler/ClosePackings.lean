module

public import Kepler.Packing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Optimal Close Packings: 2D Hexagonal, 3D FCC, and 3D Non-Lattice HCP

We construct the three classic optimal sphere packings and prove their exact asymptotic densities:
1. **2D Hexagonal Lattice** (`hexPacking`): exact density `π / √12` (proving sharpness of Thue's theorem).
2. **3D Face-Centered Cubic Lattice** (`fccPacking`): exact density `π / √18` (proving sharpness of Gauss's theorem).
3. **3D Hexagonal Close-Packed Structure** (`hcpPacking`): exact density `π / √18`, together with a
   proof that `hcpPacking` is **not** a translate of any lattice (`hcpPacking_not_translate_of_lattice`).
-/

@[expose] public section

namespace Kepler

open MeasureTheory Filter Topology

noncomputable section

/-! ### Part 1: 2D Hexagonal Lattice (`density = π / √12`) -/

/-- Generator of the 2D hexagonal lattice with basis vectors `(2, 0)` and `(1, √3)`. -/
def hexBasisMap : Euc 2 →ₗ[ℝ] Euc 2 where
  toFun x := WithLp.toLp 2 ![2 * x 0 + x 1, √3 * x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

/-- The 2D hexagonal unit-disk packing. -/
def hexPacking : Set (Euc 2) := latticeSet hexBasisMap

theorem det_hexBasisMap : LinearMap.det hexBasisMap = 2 * √3 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b hexBasisMap 0 0 = 2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hexBasisMap, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b hexBasisMap 0 1 = 1 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hexBasisMap, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b hexBasisMap 1 0 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hexBasisMap, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b hexBasisMap 1 1 = √3 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hexBasisMap, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h10, h11]
  ring

theorem det_hexBasisMap_ne_zero : LinearMap.det hexBasisMap ≠ 0 := by
  rw [det_hexBasisMap]
  positivity

theorem isPacking_hexPacking : IsPacking hexPacking := by
  rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
  have hz_ne : z₁ - z₂ ≠ 0 := by
    intro h0
    apply hne
    have : z₁ = z₂ := sub_eq_zero.mp h0
    rw [this]
  let k : Fin 2 → ℤ := z₁ - z₂
  have hdiff : hexBasisMap (intVec 2 z₁) - hexBasisMap (intVec 2 z₂) = hexBasisMap (intVec 2 k) := by
    rw [← map_sub, ← intVec_sub]
  rw [dist_eq_norm, hdiff]
  have hsq : 4 ≤ ‖hexBasisMap (intVec 2 k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, hexBasisMap, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      intVec_apply, Real.norm_eq_abs, sq_abs]
    have hmul : (√3 * (k 1 : ℝ)) ^ 2 = 3 * (k 1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hmul]
    have hint_pos : 1 ≤ (k 0) ^ 2 + k 0 * k 1 + (k 1) ^ 2 := by
      by_contra hle
      have hnonneg : 0 ≤ (2 * k 0 + k 1) ^ 2 + 3 * (k 1) ^ 2 := by positivity
      have heq : (2 * k 0 + k 1) ^ 2 + 3 * (k 1) ^ 2 = 4 * ((k 0) ^ 2 + k 0 * k 1 + (k 1) ^ 2) := by
        ring
      have h0 : (2 * k 0 + k 1) ^ 2 + 3 * (k 1) ^ 2 = 0 := by omega
      have hk1 : k 1 = 0 := by nlinarith
      have hk0 : k 0 = 0 := by nlinarith
      apply hz_ne
      funext i
      fin_cases i <;> [exact hk0; exact hk1]
    have hcast : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 0 : ℝ) * (k 1 : ℝ) + (k 1 : ℝ) ^ 2 := by
      exact_mod_cast hint_pos
    nlinarith
  nlinarith [norm_nonneg (hexBasisMap (intVec 2 k))]

theorem tendsto_packingDensityAt_hexPacking :
    Filter.Tendsto (packingDensityAt 2 hexPacking) Filter.atTop (nhds (Real.pi / √12)) := by
  have h := tendsto_packingDensityAt_lattice (by omega) hexBasisMap det_hexBasisMap_ne_zero
    isPacking_hexPacking
  have hval : (volume (Metric.ball (0 : Euc 2) 1)).toReal / |LinearMap.det hexBasisMap| =
      Real.pi / √12 := by
    rw [volume_unitBall_euc2_toReal, det_hexBasisMap, abs_of_pos (by positivity)]
    have h12 : √12 = 2 * √3 := by
      have : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h12]
  rwa [hval] at h

theorem upperDensity_hexPacking : upperDensity 2 hexPacking = Real.pi / √12 :=
  upperDensity_eq_of_tendsto tendsto_packingDensityAt_hexPacking

/-! ### Part 2: 3D Face-Centered Cubic (FCC) Lattice (`density = π / √18`) -/

/-- Generator of the 3D FCC lattice with basis vectors `(√2, √2, 0)`, `(√2, 0, √2)`, `(0, √2, √2)`. -/
def fccBasisMap : Euc 3 →ₗ[ℝ] Euc 3 where
  toFun x := WithLp.toLp 2 ![√2 * (x 0 + x 1), √2 * (x 0 + x 2), √2 * (x 1 + x 2)]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

/-- The 3D face-centered cubic (FCC) unit-sphere packing. -/
def fccPacking : Set (Euc 3) := latticeSet fccBasisMap

theorem det_fccBasisMap : LinearMap.det fccBasisMap = -4 * √2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have h00 : LinearMap.toMatrix b b fccBasisMap 0 0 = √2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b fccBasisMap 0 1 = √2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h02 : LinearMap.toMatrix b b fccBasisMap 0 2 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b fccBasisMap 1 0 = √2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b fccBasisMap 1 1 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h12 : LinearMap.toMatrix b b fccBasisMap 1 2 = √2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h20 : LinearMap.toMatrix b b fccBasisMap 2 0 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h21 : LinearMap.toMatrix b b fccBasisMap 2 1 = √2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  have h22 : LinearMap.toMatrix b b fccBasisMap 2 2 = √2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, fccBasisMap, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc √2 * 0 * √2 - √2 * √2 * √2 - √2 * √2 * √2 + √2 * √2 * 0 + 0 * √2 * √2 - 0 * 0 * 0
      = -(2 * (√2 * √2) * √2) := by ring
    _ = -4 * √2 := by rw [hsq]; ring

theorem det_fccBasisMap_ne_zero : LinearMap.det fccBasisMap ≠ 0 := by
  rw [det_fccBasisMap]
  have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem isPacking_fccPacking : IsPacking fccPacking := by
  rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
  have hz_ne : z₁ - z₂ ≠ 0 := by
    intro h0
    apply hne
    rw [sub_eq_zero.mp h0]
  let k : Fin 3 → ℤ := z₁ - z₂
  have hdiff : fccBasisMap (intVec 3 z₁) - fccBasisMap (intVec 3 z₂) = fccBasisMap (intVec 3 k) := by
    rw [← map_sub, ← intVec_sub]
  rw [dist_eq_norm, hdiff]
  have hsq : 4 ≤ ‖fccBasisMap (intVec 3 k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, fccBasisMap, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, intVec_apply, Real.norm_eq_abs, sq_abs]
    have h2 : ∀ t : ℝ, (√2 * t) ^ 2 = 2 * t ^ 2 := fun t => by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [h2]
    have hint_pos :
        1 ≤ (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + k 0 * k 1 + k 0 * k 2 + k 1 * k 2 := by
      by_contra hle
      have heq : (k 0 + k 1) ^ 2 + (k 0 + k 2) ^ 2 + (k 1 + k 2) ^ 2 =
          2 * ((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + k 0 * k 1 + k 0 * k 2 + k 1 * k 2) := by ring
      have hnn : 0 ≤ (k 0 + k 1) ^ 2 + (k 0 + k 2) ^ 2 + (k 1 + k 2) ^ 2 := by positivity
      have h0 : (k 0 + k 1) ^ 2 + (k 0 + k 2) ^ 2 + (k 1 + k 2) ^ 2 = 0 := by omega
      have h01 : k 0 + k 1 = 0 := by nlinarith
      have h02 : k 0 + k 2 = 0 := by nlinarith
      have h12 : k 1 + k 2 = 0 := by nlinarith
      have hk0 : k 0 = 0 := by omega
      have hk1 : k 1 = 0 := by omega
      have hk2 : k 2 = 0 := by omega
      apply hz_ne
      funext i
      fin_cases i <;> [exact hk0; exact hk1; exact hk2]
    have hcast :
        (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 +
          (k 0 : ℝ) * (k 1 : ℝ) + (k 0 : ℝ) * (k 2 : ℝ) + (k 1 : ℝ) * (k 2 : ℝ) := by
      exact_mod_cast hint_pos
    nlinarith
  nlinarith [norm_nonneg (fccBasisMap (intVec 3 k))]

theorem tendsto_packingDensityAt_fccPacking :
    Filter.Tendsto (packingDensityAt 3 fccPacking) Filter.atTop (nhds (Real.pi / √18)) := by
  have h := tendsto_packingDensityAt_lattice (by omega) fccBasisMap det_fccBasisMap_ne_zero
    isPacking_fccPacking
  have hval : (volume (Metric.ball (0 : Euc 3) 1)).toReal / |LinearMap.det fccBasisMap| =
      Real.pi / √18 := by
    rw [volume_unitBall_euc3_toReal, det_fccBasisMap]
    have habs : |-4 * √2| = 4 * √2 := by
      rw [show (-4 * √2 : ℝ) = -(4 * √2) by ring, abs_neg, abs_of_pos (by positivity)]
    have h18 : √18 = 3 * √2 := by
      have : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [habs, h18]
    have hne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  rwa [hval] at h

theorem upperDensity_fccPacking : upperDensity 3 fccPacking = Real.pi / √18 :=
  upperDensity_eq_of_tendsto tendsto_packingDensityAt_fccPacking

/-! ### Part 3: 3D Hexagonal Close-Packed (HCP) Non-Lattice Packing (`density = π / √18`) -/

/-- Underlying 3D lattice generator for the HCP structure:
basis `(2, 0, 0)`, `(1, √3, 0)`, `(0, 0, 4 * √(2 / 3))` with covolume `8 * √2`. -/
def hcpBasisMap : Euc 3 →ₗ[ℝ] Euc 3 where
  toFun x := WithLp.toLp 2 ![2 * x 0 + x 1, √3 * x 1, 4 * √(2 / 3) * x 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

/-- The second layer offset `(1, 1 / √3, 2 * √(2 / 3))` in the HCP structure. -/
def hcpOffset : Euc 3 :=
  WithLp.toLp 2 ![1, 1 / √3, 2 * √(2 / 3)]

/-- The 3D hexagonal close-packed (HCP) unit-sphere packing: a periodic union of two cosets of
`latticeSet hcpBasisMap`. -/
def hcpPacking : Set (Euc 3) :=
  periodicSet hcpBasisMap ({0, hcpOffset} : Finset (Euc 3))

theorem det_hcpBasisMap : LinearMap.det hcpBasisMap = 8 * √2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have h00 : LinearMap.toMatrix b b hcpBasisMap 0 0 = 2 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b hcpBasisMap 0 1 = 1 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h02 : LinearMap.toMatrix b b hcpBasisMap 0 2 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b hcpBasisMap 1 0 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b hcpBasisMap 1 1 = √3 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h12 : LinearMap.toMatrix b b hcpBasisMap 1 2 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h20 : LinearMap.toMatrix b b hcpBasisMap 2 0 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h21 : LinearMap.toMatrix b b hcpBasisMap 2 1 = 0 := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  have h22 : LinearMap.toMatrix b b hcpBasisMap 2 2 = 4 * √(2 / 3) := by
    rw [LinearMap.toMatrix_apply]; simp [b, hcpBasisMap, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hmul : √3 * √(2 / 3) = √2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  linarith [show 2 * √3 * (4 * √(2 / 3)) = 8 * (√3 * √(2 / 3)) by ring]

theorem det_hcpBasisMap_ne_zero : LinearMap.det hcpBasisMap ≠ 0 := by
  rw [det_hcpBasisMap]; positivity

theorem hcpOffset_not_mem_lattice : hcpOffset ∉ latticeSet hcpBasisMap := by
  rintro ⟨z, hz⟩
  have h2 := congrArg (fun v : Euc 3 => v 2) hz
  simp only [hcpBasisMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, intVec_apply, hcpOffset] at h2
  have hpos : (0 : ℝ) < √(2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have h2z : (2 * z 2 : ℝ) = 1 := by
    have : (2 * (z 2 : ℝ) - 1) * (2 * √(2 / 3)) = 0 := by linarith
    have hne : 2 * √(2 / 3) ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_right hne
    linarith
  have hint : 2 * z 2 = 1 := by exact_mod_cast h2z
  omega

theorem hcpOffset_ne_zero : hcpOffset ≠ 0 := fun h =>
  hcpOffset_not_mem_lattice (h ▸ ⟨0, by simp [intVec_zero]⟩)

private theorem hcp_same_coset_norm_sq {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    4 ≤ ‖hcpBasisMap (intVec 3 k)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, hcpBasisMap, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, intVec_apply, Real.norm_eq_abs, sq_abs]
  have h3 : (√3 * (k 1 : ℝ)) ^ 2 = 3 * (k 1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h23 : (4 * √(2 / 3) * (k 2 : ℝ)) ^ 2 = (32 / 3 : ℝ) * (k 2 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  rw [h3, h23]
  by_cases hk2 : k 2 = 0
  · have hxy_ne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hk
      funext i; fin_cases i <;> [exact h.1; exact h.2; exact hk2]
    have hint_pos : 1 ≤ (k 0) ^ 2 + k 0 * k 1 + (k 1) ^ 2 := by
      by_contra hle
      have heq : (2 * k 0 + k 1) ^ 2 + 3 * (k 1) ^ 2 = 4 * ((k 0) ^ 2 + k 0 * k 1 + (k 1) ^ 2) := by
        ring
      have hnn : 0 ≤ (2 * k 0 + k 1) ^ 2 + 3 * (k 1) ^ 2 := by positivity
      have h0 : (2 * k 0 + k 1) ^ 2 + 3 * (k 1) ^ 2 = 0 := by omega
      have h1 : k 1 = 0 := by nlinarith
      have h0' : k 0 = 0 := by nlinarith
      rcases hxy_ne with hne | hne <;> [exact hne h0'; exact hne h1]
    have hcast : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 0 : ℝ) * (k 1 : ℝ) + (k 1 : ℝ) ^ 2 := by
      exact_mod_cast hint_pos
    nlinarith
  · have hk2_sq : (1 : ℤ) ≤ (k 2) ^ 2 := by
      rcases lt_or_gt_of_ne hk2 with hlt | hgt <;> nlinarith
    have hk2_sqR : (1 : ℝ) ≤ (k 2 : ℝ) ^ 2 := by exact_mod_cast hk2_sq
    nlinarith [sq_nonneg (2 * (k 0 : ℝ) + (k 1 : ℝ)), sq_nonneg (k 1 : ℝ)]

private theorem hcp_cross_coset_norm_sq (k : Fin 3 → ℤ) :
    4 ≤ ‖hcpBasisMap (intVec 3 k) + hcpOffset‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.add_apply, hcpBasisMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, intVec_apply, hcpOffset, Real.norm_eq_abs, sq_abs]
  have hsqrt3_ne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hy_sq : (√3 * (k 1 : ℝ) + 1 / √3) ^ 2 = ((3 * (k 1 : ℝ) + 1) ^ 2) / 3 := by
    have h1 : √3 * (k 1 : ℝ) + 1 / √3 = (3 * (k 1 : ℝ) + 1) / √3 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    rw [h1, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hz_sq : (4 * √(2 / 3) * (k 2 : ℝ) + 2 * √(2 / 3)) ^ 2 =
      (8 / 3 : ℝ) * (2 * (k 2 : ℝ) + 1) ^ 2 := by
    have h1 : 4 * √(2 / 3) * (k 2 : ℝ) + 2 * √(2 / 3) =
        2 * √(2 / 3) * (2 * (k 2 : ℝ) + 1) := by ring
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  rw [hy_sq, hz_sq]
  have hodd_z : (1 : ℤ) ≤ (2 * k 2 + 1) ^ 2 := by
    by_cases h : 0 ≤ k 2 <;> nlinarith
  have hxy_int : (4 : ℤ) ≤ 3 * (2 * k 0 + k 1 + 1) ^ 2 + (3 * k 1 + 1) ^ 2 := by
    by_cases hk1_0 : k 1 = 0
    · rw [hk1_0]
      have : (1 : ℤ) ≤ (2 * k 0 + 1) ^ 2 := by by_cases h : 0 ≤ k 0 <;> nlinarith
      nlinarith
    · by_cases hk1_m1 : k 1 = -1
      · rw [hk1_m1]
        nlinarith [sq_nonneg (2 * k 0 + (-1) + 1)]
      · have hbig : (16 : ℤ) ≤ (3 * k 1 + 1) ^ 2 := by
          have : k 1 ≤ -2 ∨ 1 ≤ k 1 := by omega
          rcases this with h | h <;> nlinarith
        nlinarith [sq_nonneg (2 * k 0 + k 1 + 1)]
  have hodd_zR : (1 : ℝ) ≤ (2 * (k 2 : ℝ) + 1) ^ 2 := by exact_mod_cast hodd_z
  have hxy_R : (4 : ℝ) ≤ 3 * (2 * (k 0 : ℝ) + (k 1 : ℝ) + 1) ^ 2 + (3 * (k 1 : ℝ) + 1) ^ 2 := by
    exact_mod_cast hxy_int
  linarith

theorem isPacking_hcpPacking : IsPacking hcpPacking := by
  intro x hx y hy hne
  simp only [hcpPacking, periodicSet, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
    Set.mem_image, latticeSet, Set.mem_range] at hx hy
  rcases hx with ⟨c₁, rfl | rfl, _, ⟨z₁, rfl⟩, rfl⟩ <;>
  rcases hy with ⟨c₂, rfl | rfl, _, ⟨z₂, rfl⟩, rfl⟩
  · have hz : z₁ - z₂ ≠ 0 := fun h0 => hne (by simp [sub_eq_zero.mp h0])
    have hdiff : (hcpBasisMap (intVec 3 z₁) + 0) - (hcpBasisMap (intVec 3 z₂) + 0) =
        hcpBasisMap (intVec 3 (z₁ - z₂)) := by simp [intVec_sub, map_sub]
    rw [dist_eq_norm, hdiff]
    have hsq := hcp_same_coset_norm_sq hz
    nlinarith [norm_nonneg (hcpBasisMap (intVec 3 (z₁ - z₂)))]
  · have hdiff : (hcpBasisMap (intVec 3 z₂) + hcpOffset) - (hcpBasisMap (intVec 3 z₁) + 0) =
        hcpBasisMap (intVec 3 (z₂ - z₁)) + hcpOffset := by
      rw [intVec_sub, map_sub]; abel
    rw [dist_comm, dist_eq_norm, hdiff]
    have hsq := hcp_cross_coset_norm_sq (z₂ - z₁)
    nlinarith [norm_nonneg (hcpBasisMap (intVec 3 (z₂ - z₁)) + hcpOffset)]
  · have hdiff : (hcpBasisMap (intVec 3 z₁) + hcpOffset) - (hcpBasisMap (intVec 3 z₂) + 0) =
        hcpBasisMap (intVec 3 (z₁ - z₂)) + hcpOffset := by
      rw [intVec_sub, map_sub]; abel
    rw [dist_eq_norm, hdiff]
    have hsq := hcp_cross_coset_norm_sq (z₁ - z₂)
    nlinarith [norm_nonneg (hcpBasisMap (intVec 3 (z₁ - z₂)) + hcpOffset)]
  · have hz : z₁ - z₂ ≠ 0 := fun h0 => hne (by simp [sub_eq_zero.mp h0])
    have hdiff : (hcpBasisMap (intVec 3 z₁) + hcpOffset) - (hcpBasisMap (intVec 3 z₂) + hcpOffset) =
        hcpBasisMap (intVec 3 (z₁ - z₂)) := by
      rw [intVec_sub, map_sub]; abel
    rw [dist_eq_norm, hdiff]
    have hsq := hcp_same_coset_norm_sq hz
    nlinarith [norm_nonneg (hcpBasisMap (intVec 3 (z₁ - z₂)))]

theorem tendsto_packingDensityAt_hcpPacking :
    Filter.Tendsto (packingDensityAt 3 hcpPacking) Filter.atTop (nhds (Real.pi / √18)) := by
  let C : Finset (Euc 3) := {0, hcpOffset}
  have hcard : C.card = 2 := by
    dsimp [C]
    rw [Finset.card_pair hcpOffset_ne_zero.symm]
  have hcoset : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ - c₂ ∈ latticeSet hcpBasisMap → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ hmem
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rfl
    · exfalso
      rcases hmem with ⟨z, hz⟩
      apply hcpOffset_not_mem_lattice
      refine ⟨-z, ?_⟩
      dsimp only at hz ⊢
      rw [intVec_neg, map_neg, hz]; simp
    · exfalso
      simpa using hcpOffset_not_mem_lattice (by simpa using hmem)
    · rfl
  have h := tendsto_packingDensityAt_periodic (by omega) hcpBasisMap det_hcpBasisMap_ne_zero
    C hcoset isPacking_hcpPacking
  have hval : (C.card : ℝ) * (volume (Metric.ball (0 : Euc 3) 1)).toReal /
      |LinearMap.det hcpBasisMap| = Real.pi / √18 := by
    rw [hcard, volume_unitBall_euc3_toReal, det_hcpBasisMap, abs_of_pos (by positivity)]
    have h18 : √18 = 3 * √2 := by
      have : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h18]
    have hne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    ring
  rwa [hval] at h

theorem upperDensity_hcpPacking : upperDensity 3 hcpPacking = Real.pi / √18 :=
  upperDensity_eq_of_tendsto tendsto_packingDensityAt_hcpPacking

/-- The HCP close packing is genuinely **not** a translate of any additive subgroup (hence not a
lattice packing), even though it achieves the same optimal density `π / √18` as FCC. -/
theorem hcpPacking_not_translate_of_lattice :
    ¬ ∃ (t : Euc 3) (L : AddSubgroup (Euc 3)),
        hcpPacking = (fun p => t + p) '' (L : Set (Euc 3)) := by
  rintro ⟨t, L, hEq⟩
  have h0_mem : (0 : Euc 3) ∈ hcpPacking := by
    simp only [hcpPacking, periodicSet, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
      Set.mem_image, latticeSet, Set.mem_range]
    exact ⟨0, Or.inl rfl, 0, ⟨0, by simp [intVec_zero]⟩, by simp⟩
  have hc_mem : hcpOffset ∈ hcpPacking := by
    simp only [hcpPacking, periodicSet, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
      Set.mem_image, latticeSet, Set.mem_range]
    exact ⟨hcpOffset, Or.inr rfl, 0, ⟨0, by simp [intVec_zero]⟩, by simp⟩
  rw [hEq] at h0_mem hc_mem
  rcases h0_mem with ⟨a, ha, ha_eq⟩
  rcases hc_mem with ⟨b, hb, hb_eq⟩
  have h2c_mem : hcpOffset + hcpOffset ∈ hcpPacking := by
    rw [hEq]
    refine ⟨b + (b - a), L.add_mem hb (L.sub_mem hb ha), ?_⟩
    have h1 : t + b = hcpOffset := hb_eq
    have h2 : t + a = 0 := ha_eq
    calc t + (b + (b - a)) = (t + b) + (t + b) - (t + a) := by abel
      _ = hcpOffset + hcpOffset := by rw [h1, h2, sub_zero]
  simp only [hcpPacking, periodicSet, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
    Set.mem_image, latticeSet, Set.mem_range] at h2c_mem
  rcases h2c_mem with ⟨c, rfl | rfl, _, ⟨z, rfl⟩, hzeq⟩
  · -- Case 1: 2 • hcpOffset ∈ latticeSet hcpBasisMap ⇒ √3 * z 1 = 2 / √3 ⇒ 3 * z 1 = 2.
    have hy := congrArg (fun v : Euc 3 => v 1) hzeq
    simp only [PiLp.add_apply, hcpBasisMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, intVec_apply, hcpOffset, add_zero] at hy
    have hsqrt3_ne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h3z : (3 * (z 1 : ℝ)) = 2 := by
      have hmul := congrArg (fun u => u * √3) hy
      have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      have h1 : √3 * (z 1 : ℝ) * √3 = 3 * (z 1 : ℝ) := by
        calc √3 * (z 1 : ℝ) * √3 = (√3 * √3) * (z 1 : ℝ) := by ring
          _ = 3 * (z 1 : ℝ) := by rw [hsq]
      have h2 : (1 / √3 + 1 / √3) * √3 = 2 := by field_simp; ring
      linarith
    have hint : 3 * z 1 = 2 := by exact_mod_cast h3z
    omega
  · -- Case 2: 2 • hcpOffset ∈ latticeSet hcpBasisMap + hcpOffset ⇒ hcpOffset ∈ latticeSet hcpBasisMap.
    apply hcpOffset_not_mem_lattice
    refine ⟨z, add_right_cancel hzeq⟩

end

end Kepler
