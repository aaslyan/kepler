# Gauss 3D Lattice Kepler & Thue 2D General Kepler Theorems in Lean 4

A complete, self-contained formalization of **Gauss's 3D Lattice Kepler Theorem (1831)**, **Thue's 2D General Non-Lattice Kepler Theorem (1892 / Fejes Tóth 1940)**, and exact asymptotic densities of the **2D hexagonal**, **3D face-centered cubic (FCC)**, and **3D non-lattice hexagonal close-packed (HCP)** sphere packings in **Lean 4** (`v4.36.0`) and **Mathlib**.

- **Zero `sorry`s, zero `admit`s, zero custom axioms**
- **Standard Lean axioms only**: `[propext, Classical.choice, Quot.sound]`
- **Clean build**: 0 errors, 0 warnings (3,331 lines of Lean across 6 modules)

## Main Theorems

All headline results are exported from [`Kepler.lean`](Kepler.lean) and assembled in [`Kepler/Theorem.lean`](Kepler/Theorem.lean).

### 1. Gauss's 3D Lattice Kepler Theorem (1831) — Sharp Optimality

```lean
theorem gauss_3d_lattice_kepler (T : Euc 3 →ₗ[ℝ] Euc 3) (hdet : LinearMap.det T ≠ 0)
    (hpack : IsPacking (latticeSet T)) :
    upperDensity 3 (latticeSet T) ≤ Real.pi / √18
```

Every 3-dimensional lattice unit-sphere packing $\Lambda = T(\mathbb{Z}^3)$ ($\det T \ne 0$) satisfies $|\det T| \ge 4\sqrt{2}$ (`gauss_3d_covolume_ge`, equivalently Hermite's constant $\gamma_3^3 = 2$) and has asymptotic upper packing density at most $\pi / \sqrt{18} \approx 0.74048$.

This bound is attained with exact convergence by both the **FCC lattice** (`fccPacking`) and the **HCP non-lattice close packing** (`hcpPacking`):

```lean
theorem gauss_3d_lattice_kepler_optimal :
    (∀ (T : Euc 3 →ₗ[ℝ] Euc 3), LinearMap.det T ≠ 0 → IsPacking (latticeSet T) →
      upperDensity 3 (latticeSet T) ≤ Real.pi / √18) ∧
    (IsPacking fccPacking ∧
      Filter.Tendsto (packingDensityAt 3 fccPacking) Filter.atTop (nhds (Real.pi / √18))) ∧
    (IsPacking hcpPacking ∧
      Filter.Tendsto (packingDensityAt 3 hcpPacking) Filter.atTop (nhds (Real.pi / √18)) ∧
      ¬ ∃ (t : Euc 3) (L : AddSubgroup (Euc 3)),
          hcpPacking = (fun p => t + p) '' (L : Set (Euc 3)))
```

### 2. Thue's 2D General Non-Lattice Kepler Theorem (1892 / Fejes Tóth 1940) — Sharp Optimality

```lean
theorem thue_2d_finite_radius_bound {S : Set (Euc 2)} (hS : IsPacking S) {R : ℝ} (hR : 0 < R) :
    packingDensityAt 2 S R ≤ (Real.pi / √12) * ((R + 1 + R0) / R) ^ 2

theorem thue_2d_kepler {S : Set (Euc 2)} (hS : IsPacking S) :
    upperDensity 2 S ≤ Real.pi / √12
```

For **every** arbitrary (not necessarily lattice or periodic) unit-disk packing $S \subseteq \mathbb{R}^2$, its asymptotic upper packing density is at most $\pi / \sqrt{12} \approx 0.90690$, attained with exact convergence by the 2D hexagonal lattice (`hexPacking`):

```lean
theorem thue_2d_kepler_optimal :
    (∀ S : Set (Euc 2), IsPacking S → upperDensity 2 S ≤ Real.pi / √12) ∧
    (IsPacking hexPacking ∧
      Filter.Tendsto (packingDensityAt 2 hexPacking) Filter.atTop (nhds (Real.pi / √12)))
```

### 3. Full 3D Non-Lattice Kepler Conjecture Statement & Sharp Lower Bounds

[`Kepler/Theorem.lean`](Kepler/Theorem.lean) also states the full 3D non-lattice conjecture `KeplerConjecture3D` (proved by Hales via Flyspeck) and verifies (`kepler3D_lower_bound`) that $\pi / \sqrt{18}$ is attained by both a lattice packing (`fccPacking`) and a genuinely non-lattice packing (`hcpPacking`).

## Proof Architecture

| Module | Lines | Contents |
|---|---:|---|
| [`Kepler/Packing.lean`](Kepler/Packing.lean) | 723 | `IsPacking`, `covered`, `packingDensityAt`, `upperDensity`, explicit 2D/3D ball volume formulas (`π r²`, `(4/3) π r³`), local finiteness of packings, and the general $n$-dimensional periodic/lattice density convergence theorem (`tendsto_packingDensityAt_periodic`). |
| [`Kepler/Gauss3D.lean`](Kepler/Gauss3D.lean) | 1,058 | 3D Gram-determinant formula, Minkowski-reduced basis via successive minima, 8-point Bernoulli convexity proof that $\Lambda = \mathbb{Z} v_0 + \mathbb{Z} v_1 + \mathbb{Z} v_2$, unimodularity of lattice basis change, sharp $\det(G) \ge \frac{1}{2}abc$ inequality, and `gauss_3d_lattice_kepler`. |
| [`Kepler/ClosePackings.lean`](Kepler/ClosePackings.lean) | 472 | Explicit constructions, packing proofs, exact density limits for `hexPacking` ($\pi/\sqrt{12}$), `fccPacking` ($\pi/\sqrt{18}$), and `hcpPacking` ($\pi/\sqrt{18}$), plus the proof that `hcpPacking` is not a translate of any lattice (`hcpPacking_not_translate_of_lattice`). |
| [`Kepler/Thue2D.lean`](Kepler/Thue2D.lean) | 998 | Truncated Voronoi cells $V(p) \cap B(p, 2/\sqrt{3})$, 3-point identity proving pairwise disjointness of neighbor caps, circle-arc sum bound $\sum \theta_q \le \pi$, exact circular cap area via isometric rotation + Tonelli + FTC, concavity of $\sin$ on $[0, \pi]$, area lower bound $\ge 2\sqrt{3}$, and `thue_2d_kepler`. |
| [`Kepler/Theorem.lean`](Kepler/Theorem.lean) | 73 | Combined sharp optimality theorems (`gauss_3d_lattice_kepler_optimal`, `thue_2d_kepler_optimal`) and `KeplerConjecture3D` / `kepler3D_lower_bound`. |
| [`Kepler.lean`](Kepler.lean) | 7 | Root module re-exporting the full library. |

## Building & Verifying

Requires [elan](https://github.com/leanprover/elan) (Lean toolchain `leanprover/lean4:v4.36.0`).

```bash
lake exe cache get
lake build
```

To audit the axioms of all main theorems:

```bash
lake env lean --stdin <<'EOF'
import Kepler
#print axioms Kepler.gauss_3d_lattice_kepler
#print axioms Kepler.gauss_3d_lattice_kepler_optimal
#print axioms Kepler.thue_2d_kepler
#print axioms Kepler.thue_2d_kepler_optimal
#print axioms Kepler.tendsto_packingDensityAt_hexPacking
#print axioms Kepler.tendsto_packingDensityAt_fccPacking
#print axioms Kepler.tendsto_packingDensityAt_hcpPacking
#print axioms Kepler.hcpPacking_not_translate_of_lattice
#print axioms Kepler.kepler3D_lower_bound
EOF
```

Expected output: every theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## Palomar statement files

`Challenge.lean` repeats the definitions of [`Kepler/Statement.lean`](Kepler/Statement.lean)
verbatim and states `gauss_3d_covolume_ge`, `gauss_3d_lattice_kepler_optimal` and
`thue_2d_kepler_optimal`; `Solution.lean` imports the development, which proves them under the
same names. To check the pair the way the Palomar registry does (Linux, with `bwrap`):

```bash
./scripts/verify-comparator.sh
```

## References

- C. F. Gauss, *Untersuchungen über die Eigenschaften der positiven ternären quadratischen Formen von Ludwig August Seeber*, Göttingische Gelehrte Anzeigen (1831).
- A. Thue, *Om nogle geometrisk-taltheoretiske Theoremer*, Forhandlingerne ved de Skandinaviske Naturforskeres **14** (1892), 352–353.
- L. Fejes Tóth, *Über einen geometrischen Satz*, Math. Z. **46** (1940), 83–85.
- T. C. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi **5** (2017), e2.
