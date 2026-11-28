module

public import Kepler.Packing
public import Kepler.Gauss3D
public import Kepler.ClosePackings
public import Kepler.Thue2D

/-!
# Main Theorems: Gauss 3D Lattice Kepler, Thue 2D General Kepler, and Optimal Packings

This module collects the headline results of the formalization:

- `gauss_3d_lattice_kepler_optimal`: Gauss's 1831 theorem that every 3D lattice sphere packing
  has upper density `≤ π / √18`, together with exact attainment by the FCC lattice (`fccPacking`)
  and by the non-lattice HCP close packing (`hcpPacking`).
- `thue_2d_kepler_optimal`: Thue's 1892 / Fejes Tóth's 1940 theorem that every arbitrary
  (non-lattice) 2D unit-disk packing has upper density `≤ π / √12`, together with exact
  attainment by the hexagonal lattice (`hexPacking`).
- `KeplerConjecture3D`: Formal statement of the full 3D non-lattice Kepler conjecture, with
  matching lower bounds from both `fccPacking` and `hcpPacking`.
-/

@[expose] public section

namespace Kepler

open MeasureTheory Filter Topology

/-- **Gauss's 3D Lattice Kepler Theorem (1831) — Sharp Optimality**:
1. Every 3D lattice unit-sphere packing `Λ = T(ℤ³)` (`det T ≠ 0`) satisfies
   `upperDensity 3 Λ ≤ π / √18`.
2. This bound is attained with exact convergence by the face-centered cubic lattice `fccPacking`.
3. This bound is also attained with exact convergence by the hexagonal close-packed structure
   `hcpPacking`, which is not a translate of any lattice. -/
theorem gauss_3d_lattice_kepler_optimal :
    (∀ (T : Euc 3 →ₗ[ℝ] Euc 3), LinearMap.det T ≠ 0 → IsPacking (latticeSet T) →
      upperDensity 3 (latticeSet T) ≤ Real.pi / √18) ∧
    (IsPacking fccPacking ∧
      Filter.Tendsto (packingDensityAt 3 fccPacking) Filter.atTop (nhds (Real.pi / √18))) ∧
    (IsPacking hcpPacking ∧
      Filter.Tendsto (packingDensityAt 3 hcpPacking) Filter.atTop (nhds (Real.pi / √18)) ∧
      ¬ ∃ (t : Euc 3) (L : AddSubgroup (Euc 3)),
          hcpPacking = (fun p => t + p) '' (L : Set (Euc 3))) :=
  ⟨fun T hdet hpack => gauss_3d_lattice_kepler T hdet hpack,
   ⟨isPacking_fccPacking, tendsto_packingDensityAt_fccPacking⟩,
   ⟨isPacking_hcpPacking, tendsto_packingDensityAt_hcpPacking, hcpPacking_not_translate_of_lattice⟩⟩

/-- **Thue's 2D General Kepler Theorem (1892 / Fejes Tóth 1940) — Sharp Optimality**:
1. Every arbitrary (not necessarily lattice or periodic) 2D unit-disk packing `S ⊆ ℝ²` satisfies
   `upperDensity 2 S ≤ π / √12`.
2. This bound is attained with exact convergence by the 2D hexagonal lattice `hexPacking`. -/
theorem thue_2d_kepler_optimal :
    (∀ S : Set (Euc 2), IsPacking S → upperDensity 2 S ≤ Real.pi / √12) ∧
    (IsPacking hexPacking ∧
      Filter.Tendsto (packingDensityAt 2 hexPacking) Filter.atTop (nhds (Real.pi / √12))) :=
  ⟨fun _ hS => thue_2d_kepler hS, ⟨isPacking_hexPacking, tendsto_packingDensityAt_hexPacking⟩⟩

/-- Formal statement of the full 3D non-lattice Kepler Conjecture (proved by Hales via Flyspeck). -/
def KeplerConjecture3D : Prop :=
  ∀ S : Set (Euc 3), IsPacking S → upperDensity 3 S ≤ Real.pi / √18

/-- The constant `π / √18` in `KeplerConjecture3D` cannot be improved: both `fccPacking` and
the non-lattice `hcpPacking` achieve exact density `π / √18`. -/
theorem kepler3D_lower_bound :
    ∃ S_lat S_nonlat : Set (Euc 3),
      IsPacking S_lat ∧ upperDensity 3 S_lat = Real.pi / √18 ∧
      IsPacking S_nonlat ∧ upperDensity 3 S_nonlat = Real.pi / √18 ∧
      ¬ ∃ (t : Euc 3) (L : AddSubgroup (Euc 3)),
          S_nonlat = (fun p => t + p) '' (L : Set (Euc 3)) :=
  ⟨fccPacking, hcpPacking, isPacking_fccPacking, upperDensity_fccPacking,
   isPacking_hcpPacking, upperDensity_hcpPacking, hcpPacking_not_translate_of_lattice⟩

end Kepler
