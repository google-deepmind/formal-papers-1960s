module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. A. Horn, "A Theorem on Convex Hulls",
   horn-theorem-convex-hulls-1969. Public domain dedication under CC PDM 1.0
   (https://creativecommons.org/publicdomain/mark/1.0/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A Theorem on Convex Hulls (Horn, 1969)

Lean 4 formalization of W. A. Horn, *"A Theorem on Convex Hulls"*, Journal of Research of the
National Bureau of Standards—B. Mathematical Sciences, Vol. 73B, No. 4 (1969), pp. 307–308.

Given a bounded subset `S` of a real inner product space `E` (in particular, a real Hilbert space)
and a point `p` in the interior of `K = convexHull ℝ S`, write
`δ = Metric.diam S`, `Δ = Metric.infDist p (frontier K)`,
`R*(p) = δ ^ 2 / (2 * Δ)`, and `R(p) = δ ^ 2 / (2 * Δ) + δ`.

## Main declarations

- `diam_convexHull`, `infDist_frontier_convexHull_le_diam`: standing properties `diam K = diam S`
  and `d(p, ∂K) ≤ diam S` (`main.tex:52-53`).
- `theorem_1`: every closed ball `B` of radius `> R*(p)` with `p ∈ ∂B` meets `S` (`main.tex:64`).
- `theorem_2`: every closed ball `B` of radius `> R(p)` containing `p` meets `S` (`main.tex:67`).
- `boundary_counterexample`: non-interior boundary points `p ∈ (K ∩ ∂K) \ S` need not satisfy
  the large-ball intersection property (`main.tex:48`).
- `horn_unitDisk_witness`: explicit non-vacuous evaluation on the unit circle `sphere 0 1`
  (convex hull `closedBall 0 1`, `p = 0 ∉ S`) in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.horn_theorem_convex_hulls_1969

section StandingProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Taking the convex hull preserves metric diameter (`main.tex:52`):
`Metric.diam (convexHull ℝ S) = Metric.diam S`. -/
theorem diam_convexHull (S : Set E) :
    Metric.diam (convexHull ℝ S) = Metric.diam S :=
  convexHull_diam S

/-- If `E` is nontrivial, `S` is bounded, and `p ∈ interior (convexHull ℝ S)`, then the frontier
of `convexHull ℝ S` is nonempty. -/
theorem frontier_convexHull_nonempty [Nontrivial E] {S : Set E} (hS : Bornology.IsBounded S)
    {p : E} (hp : p ∈ interior (convexHull ℝ S)) :
    (frontier (convexHull ℝ S)).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hsub : (Set.univ : Set E) ⊆ interior (convexHull ℝ S) ∪ (closure (convexHull ℝ S))ᶜ := by
    intro x _
    by_cases hx : x ∈ closure (convexHull ℝ S)
    · left
      by_contra hnot
      have hxfr : x ∈ frontier (convexHull ℝ S) := ⟨hx, hnot⟩
      rw [hfr] at hxfr
      exact hxfr
    · exact Or.inr hx
  have hall : (Set.univ : Set E) ⊆ interior (convexHull ℝ S) :=
    isPreconnected_univ.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset_closure)
      hsub ⟨p, Set.mem_univ p, hp⟩
  rcases isBounded_iff_forall_norm_le.mp (isBounded_convexHull.mpr hS) with ⟨R, hR⟩
  rcases exists_norm_eq E (by positivity : (0 : ℝ) ≤ max R 0 + 1) with ⟨z, hz⟩
  have hzK : z ∈ convexHull ℝ S := interior_subset (hall (Set.mem_univ z))
  have hzR := hR z hzK
  rw [hz] at hzR
  linarith [le_max_left R 0]

/-- If `E` is nontrivial, `S` is bounded, and `p ∈ interior (convexHull ℝ S)`, then
`0 < Metric.infDist p (frontier (convexHull ℝ S))`. -/
theorem infDist_frontier_convexHull_pos [Nontrivial E] {S : Set E} (hS : Bornology.IsBounded S)
    {p : E} (hp : p ∈ interior (convexHull ℝ S)) :
    0 < Metric.infDist p (frontier (convexHull ℝ S)) := by
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
  have hne := frontier_convexHull_nonempty hS hp
  refine hε.trans_le ((Metric.le_infDist hne).mpr fun y hy ↦ ?_)
  by_contra hlt
  push Not at hlt
  have hyball : y ∈ Metric.ball p ε := by simpa [Metric.mem_ball, dist_comm] using hlt
  exact hy.2 (hball hyball)

/-- If `E` is nontrivial, `S` is bounded, and `p ∈ interior (convexHull ℝ S)`, then
`0 < Metric.diam S`. -/
theorem diam_pos_of_mem_interior_convexHull [Nontrivial E] {S : Set E}
    (hS : Bornology.IsBounded S) {p : E} (hp : p ∈ interior (convexHull ℝ S)) :
    0 < Metric.diam S := by
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
  rcases exists_norm_eq E (by positivity : (0 : ℝ) ≤ ε / 2) with ⟨v, hv⟩
  have hvball : p + v ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
    linarith
  have hvK : p + v ∈ convexHull ℝ S := interior_subset (hball hvball)
  have hpK : p ∈ convexHull ℝ S := interior_subset hp
  have hle : dist (p + v) p ≤ Metric.diam (convexHull ℝ S) :=
    Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr hS) hvK hpK
  rw [diam_convexHull S, dist_eq_norm, add_sub_cancel_left, hv] at hle
  linarith

/-- For any bounded `S` and `p ∈ interior (convexHull ℝ S)`, the distance from `p` to the
frontier of `convexHull ℝ S` is at most the diameter of `S` (`main.tex:53`). -/
theorem infDist_frontier_convexHull_le_diam {S : Set E} (hS : Bornology.IsBounded S)
    {p : E} (hp : p ∈ interior (convexHull ℝ S)) :
    Metric.infDist p (frontier (convexHull ℝ S)) ≤ Metric.diam S := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hK : convexHull ℝ S = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x p]
      exact interior_subset hp
    rw [hK, frontier_univ, Metric.infDist_empty]
    exact Metric.diam_nonneg
  · obtain ⟨y, hy⟩ := frontier_convexHull_nonempty hS hp
    have hcl : Bornology.IsBounded (closure (convexHull ℝ S)) :=
      (isBounded_convexHull.mpr hS).closure
    have hpcl : p ∈ closure (convexHull ℝ S) := interior_subset_closure hp
    have hycl : y ∈ closure (convexHull ℝ S) := hy.1
    calc Metric.infDist p (frontier (convexHull ℝ S))
      _ ≤ dist p y := Metric.infDist_le_dist_of_mem hy
      _ ≤ Metric.diam (closure (convexHull ℝ S)) := Metric.dist_le_diam_of_mem hcl hpcl hycl
      _ = Metric.diam (convexHull ℝ S) := Metric.diam_closure _
      _ = Metric.diam S := diam_convexHull S

/-- The open ball centered at `p ∈ interior K` of radius `Δ = infDist p (frontier K)` lies inside
`interior K` (`main.tex:87`). -/
theorem ball_infDist_frontier_subset_interior {K : Set E} {p : E} (hp : p ∈ interior K) :
    Metric.ball p (Metric.infDist p (frontier K)) ⊆ interior K := by
  intro z hz
  rw [Metric.mem_ball, dist_comm] at hz
  let γ : ℝ → E := fun t ↦ (1 - t) • p + t • z
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hconn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected.image γ hcont.continuousOn
  have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ interior K ∪ (closure K)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hw : γ t ∈ closure K
    · left
      by_contra hnot
      have hwfr : γ t ∈ frontier K := ⟨hw, hnot⟩
      have hdist_le : dist p (γ t) ≤ dist p z := by
        have hdiff : p - γ t = t • (p - z) := by
          dsimp [γ]
          calc p - ((1 - t) • p + t • z)
            _ = (1 : ℝ) • p - (1 - t) • p - t • z := by rw [one_smul]; module
            _ = t • p - t • z := by rw [← sub_smul]; simp
            _ = t • (p - z) := (smul_sub t p z).symm
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
        exact mul_le_of_le_one_left dist_nonneg ht.2
      have hinf : Metric.infDist p (frontier K) ≤ dist p (γ t) :=
        Metric.infDist_le_dist_of_mem hwfr
      linarith
    · exact Or.inr hw
  have hne : (γ '' Set.Icc (0 : ℝ) 1 ∩ interior K).Nonempty :=
    ⟨p, ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hp⟩
  have himg := hconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hsub hne
  exact himg ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [γ]⟩

end StandingProperties

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 1** (`main.tex:64`): Let `S ⊆ E` be bounded and `p ∈ interior (convexHull ℝ S)`.
Every closed ball `B = Metric.closedBall c r` with radius
`r > R*(p) = (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S)))` and
`p ∈ ∂B` meets `S`. -/
theorem theorem_1 {S : Set E} (hS : Bornology.IsBounded S) {p : E}
    (hp : p ∈ interior (convexHull ℝ S)) {c : E} {r : ℝ}
    (hr : (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) < r)
    (hpB : p ∈ frontier (Metric.closedBall c r)) :
    (Metric.closedBall c r ∩ S).Nonempty := by
  have hr_nonneg :
      0 ≤ (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) :=
    div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le Metric.infDist_nonneg)
  have hr_pos : 0 < r := hr_nonneg.trans_lt hr
  rw [frontier_closedBall c hr_pos.ne'] at hpB
  have hp_dist : dist p c = r := hpB
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exfalso
    rw [Subsingleton.elim p c, dist_self] at hp_dist
    linarith
  · set K := convexHull ℝ S
    set δ := Metric.diam S
    set Δ := Metric.infDist p (frontier K)
    have hΔ_pos : 0 < Δ := infDist_frontier_convexHull_pos hS hp
    have h_quad : δ ^ 2 < 2 * r * Δ := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Δ)).mp hr
      linarith
    -- Choose `η` with `0 < η < Δ` and `δ ^ 2 < 2 * r * η` (`main.tex:85`).
    set η : ℝ := (δ ^ 2 / (2 * r) + Δ) / 2
    have hη_def : η = (δ ^ 2 / (2 * r) + Δ) / 2 := rfl
    have hη_pos : 0 < η := by
      have h0 : 0 ≤ δ ^ 2 / (2 * r) := by positivity
      linarith
    have hη_lt_Δ : η < Δ := by
      have h1 : δ ^ 2 / (2 * r) < Δ := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * r)]
        linarith
      linarith
    have hη_quad : δ ^ 2 < 2 * r * η := by
      have h2r : 2 * r ≠ 0 := by positivity
      calc δ ^ 2 = δ ^ 2 / 2 + δ ^ 2 / 2 := by ring
        _ < δ ^ 2 / 2 + r * Δ := by linarith
        _ = 2 * r * η := by rw [hη_def]; field_simp
    -- Unit vector `u` in the direction of `p - c`, so `p = c + r • u` (`main.tex:75`).
    set u : E := r⁻¹ • (p - c)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← dist_eq_norm, hp_dist,
        inv_mul_cancel₀ hr_pos.ne']
    have hu_sq : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hp_eq : p - c = r • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    -- Show `E₂ ∩ S` is nonempty using `w = p - ((η + Δ) / 2) • u ∈ ball p Δ ⊆ K` (`main.tex:87`).
    set w : E := p - ((η + Δ) / 2) • u
    have hw_ball : w ∈ Metric.ball p Δ := by
      rw [Metric.mem_ball, dist_eq_norm, show w - p = -(((η + Δ) / 2) • u) by dsimp [w]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
      linarith
    have hw_K : w ∈ K := interior_subset (ball_infDist_frontier_subset_interior hp hw_ball)
    have hw_inner : ⟪w - c, u⟫ < r - η := by
      have hwc : w - c = (r - (η + Δ) / 2) • u := by
        calc w - c = (p - c) - ((η + Δ) / 2) • u := by dsimp [w]; abel
          _ = r • u - ((η + Δ) / 2) • u := by rw [hp_eq]
          _ = (r - (η + Δ) / 2) • u := (sub_smul _ _ _).symm
      rw [hwc, inner_smul_left, conj_trivial, hu_sq, mul_one]
      linarith
    have hC_conv : Convex ℝ {x : E | r - η ≤ ⟪x - c, u⟫} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change r - η ≤ ⟪(a • x₁ + b • x₂) - c, u⟫
      have hsplit : a • x₁ + b • x₂ - c = a • (x₁ - c) + b • (x₂ - c) := by
        calc a • x₁ + b • x₂ - c
          _ = a • x₁ + b • x₂ - (a + b) • c := by rw [hab, one_smul]
          _ = a • x₁ + b • x₂ - (a • c + b • c) := by rw [add_smul]
          _ = a • (x₁ - c) + b • (x₂ - c) := by module
      rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      have h1 : a * (r - η) ≤ a * ⟪x₁ - c, u⟫ := mul_le_mul_of_nonneg_left hx₁ ha
      have h2 : b * (r - η) ≤ b * ⟪x₂ - c, u⟫ := mul_le_mul_of_nonneg_left hx₂ hb
      linarith [show a * (r - η) + b * (r - η) = r - η by rw [← add_mul, hab, one_mul]]
    have hE2_ne : ∃ x ∈ S, ⟪x - c, u⟫ ≤ r - η := by
      by_contra hnone
      push Not at hnone
      have hSC : S ⊆ {x : E | r - η ≤ ⟪x - c, u⟫} := fun x hx ↦ (hnone x hx).le
      have hKC : K ⊆ {x : E | r - η ≤ ⟪x - c, u⟫} := convexHull_min hSC hC_conv
      exact (hKC hw_K).not_gt hw_inner
    -- Show every `x ∈ E₂ ∩ S` belongs to `Metric.closedBall c r` (`main.tex:89-120`).
    rcases hE2_ne with ⟨x, hxS, hxE2⟩
    refine ⟨x, ?_, hxS⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    set θ : ℝ := ⟪x - c, u⟫
    set y : E := (x - c) - θ • u
    have hyu : ⟪y, u⟫ = 0 := by
      dsimp [y]
      rw [inner_sub_left, inner_smul_left, conj_trivial, hu_sq, mul_one, sub_self]
    have hxc_decomp : x - c = y + θ • u := by
      dsimp [y]
      abel
    have hxc_sq : ‖x - c‖ ^ 2 = ‖y‖ ^ 2 + θ ^ 2 := by
      rw [hxc_decomp, norm_add_sq_real, inner_smul_right, hyu, mul_zero, norm_smul, hu_norm,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hxp_decomp : x - p = y + (θ - r) • u := by
      calc x - p = (x - c) - (p - c) := by abel
        _ = (y + θ • u) - r • u := by rw [hxc_decomp, hp_eq]
        _ = y + (θ - r) • u := by rw [sub_smul]; abel
    have hxp_sq : ‖x - p‖ ^ 2 = ‖y‖ ^ 2 + (θ - r) ^ 2 := by
      rw [hxp_decomp, norm_add_sq_real, inner_smul_right, hyu, mul_zero, norm_smul, hu_norm,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hxp_le : ‖x - p‖ ≤ δ := by
      rw [← dist_eq_norm]
      change dist x p ≤ Metric.diam S
      rw [← diam_convexHull S]
      exact Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr hS)
        (subset_convexHull ℝ S hxS) (interior_subset hp)
    have hxp_sq_le : ‖x - p‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxp_le 2
    have hxc_sq_lt : ‖x - c‖ ^ 2 < r ^ 2 := by
      have h1 : ‖x - c‖ ^ 2 ≤ δ ^ 2 + 2 * r * θ - r ^ 2 := by linarith
      have h2 : 2 * r * θ ≤ 2 * r * (r - η) := by nlinarith
      linarith
    have hxc_lt : ‖x - c‖ < r := by
      nlinarith [norm_nonneg (x - c)]
    exact hxc_lt.le

/-- **Theorem 2** (`main.tex:67`): Let `S ⊆ E` be bounded and `p ∈ interior (convexHull ℝ S)`.
Every closed ball `B = Metric.closedBall c r` with radius `r > R(p) = R*(p) + Metric.diam S`
containing `p` meets `S`. -/
theorem theorem_2 {S : Set E} (hS : Bornology.IsBounded S) {p : E}
    (hp : p ∈ interior (convexHull ℝ S)) {c : E} {r : ℝ}
    (hr : (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) +
      Metric.diam S < r)
    (hpB : p ∈ Metric.closedBall c r) :
    (Metric.closedBall c r ∩ S).Nonempty := by
  have hKne : (convexHull ℝ S).Nonempty := ⟨p, interior_subset hp⟩
  obtain ⟨x₀, hx₀S⟩ := convexHull_nonempty_iff.mp hKne
  set rStar : ℝ :=
    (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S)))
  have hrStar_nonneg : 0 ≤ rStar :=
    div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le Metric.infDist_nonneg)
  by_cases hcase : dist c p ≤ rStar
  · refine ⟨x₀, ?_, hx₀S⟩
    rw [Metric.mem_closedBall]
    have hx₀p : dist x₀ p ≤ Metric.diam S := by
      rw [← diam_convexHull S]
      exact Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr hS)
        (subset_convexHull ℝ S hx₀S) (interior_subset hp)
    have hpc : dist p c ≤ rStar := by rwa [dist_comm]
    have htri := dist_triangle x₀ p c
    linarith
  · push Not at hcase
    have hp_dist : dist p c ≤ r := hpB
    have hcp_le : dist c p ≤ r := by rwa [dist_comm]
    have hcp_pos : 0 < dist c p := hrStar_nonneg.trans_lt hcase
    have hp_fr : p ∈ frontier (Metric.closedBall c (dist c p)) := by
      rw [frontier_closedBall c hcp_pos.ne', Metric.mem_sphere, dist_comm]
    obtain ⟨x, hxBstar, hxS⟩ := theorem_1 hS hp hcase hp_fr
    exact ⟨x, Metric.closedBall_subset_closedBall hcp_le hxBstar, hxS⟩

end MainTheorems

section Witnesses

/-- Counterexample illustrating the introductory remark (`main.tex:46-48`): if `p ∈ K` lies in
the boundary `frontier (convexHull ℝ S)` rather than `interior (convexHull ℝ S)` (with `p ∉ S`),
then arbitrarily large closed balls containing `p` can be disjoint from `S`. -/
theorem boundary_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      Bornology.IsBounded S ∧ p ∈ convexHull ℝ S ∧ p ∈ frontier (convexHull ℝ S) ∧ p ∉ S ∧
        ∀ R : ℝ, 0 < R → ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
          R < r ∧ p ∈ Metric.closedBall c r ∧ Disjoint (Metric.closedBall c r) S := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {e0, -e0}
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ S := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • (-e0) := by
      simp [smul_neg]
    rw [h0]
    exact convex_convexHull ℝ S (subset_convexHull ℝ S (by simp [S]))
      (subset_convexHull ℝ S (by simp [S])) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, 0, ?_, h0K, ?_, ?_, ?_⟩
  · exact (Bornology.isBounded_singleton.insert e0)
  · refine ⟨subset_closure h0K, ?_⟩
    intro h0int
    rcases Metric.isOpen_iff.mp isOpen_interior 0 h0int with ⟨ε, hε, hball⟩
    have hpt : (ε / 2) • e1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
      have he1 : ‖e1‖ = 1 := by simp [e1]
      rw [he1, mul_one]
      linarith
    have hptK : (ε / 2) • e1 ∈ convexHull ℝ S := interior_subset (hball hpt)
    have hsub : S ⊆ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, e1⟫ = 0} := by
      intro x hx
      rcases hx with rfl | rfl
      · simp [e0, e1, PiLp.inner_apply]
      · simp [e0, e1, PiLp.inner_apply]
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, e1⟫ = 0} := by
      intro x₁ hx₁ x₂ hx₂ a b _ _ _
      change ⟪a • x₁ + b • x₂, e1⟫ = 0
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        hx₁, hx₂, mul_zero, mul_zero, add_zero]
    have hinner0 : ⟪(ε / 2) • e1, e1⟫ = 0 := convexHull_min hsub hconv hptK
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hinner0
    have he1 : ‖e1‖ = 1 := by simp [e1]
    rw [he1] at hinner0
    linarith
  · intro h0S
    rcases h0S with h | h
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [e0] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [e0] at this
  · intro R hR
    refine ⟨(R + 1) • e1, R + 1, by linarith, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_left, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have he1 : ‖e1‖ = 1 := by simp [e1]
      rw [he1, mul_one]
    · rw [Set.disjoint_left]
      intro x hxB hxS
      rw [Metric.mem_closedBall, dist_eq_norm] at hxB
      have he0e1 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, PiLp.inner_apply]
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have he1_norm : ‖e1‖ = 1 := by simp [e1]
      have hsq : ‖x - (R + 1) • e1‖ ^ 2 = (R + 1) ^ 2 + 1 := by
        rcases hxS with rfl | rfl
        · rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_right, inner_smul_right, he0e1,
            mul_zero, neg_zero, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
            he0_norm, he1_norm, mul_one]
          ring
        · rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_left, inner_neg_right,
            inner_smul_right, he0e1, mul_zero, neg_zero, neg_zero, norm_neg, norm_neg,
            norm_smul, Real.norm_of_nonneg (by linarith), he0_norm, he1_norm, mul_one]
          ring
      have hsq_le : ‖x - (R + 1) • e1‖ ^ 2 ≤ (R + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxB 2
      linarith

/-- Non-vacuous explicit witness in `EuclideanSpace ℝ (Fin 2)` evaluating `R*(0) = 2`,
`R(0) = 4`, and applying both `theorem_1` and `theorem_2` to the unit circle `S = sphere 0 1`
(whose convex hull is the closed unit disk `closedBall 0 1`, with `p = 0 ∉ S`). -/
theorem horn_unitDisk_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let p : EuclideanSpace ℝ (Fin 2) := 0
    Bornology.IsBounded S ∧
      p ∉ S ∧
      p ∈ interior (convexHull ℝ S) ∧
      Metric.diam S = 2 ∧
      Metric.infDist p (frontier (convexHull ℝ S)) = 1 ∧
      (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) = 2 ∧
      (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) +
        Metric.diam S = 4 ∧
      (Metric.closedBall ((3 : ℝ) • EuclideanSpace.single 0 1) 3 ∩ S).Nonempty ∧
      (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 5 ∩ S).Nonempty := by
  intro S p
  have hS : Bornology.IsBounded S := Metric.isBounded_sphere
  have hpS : p ∉ S := by simp [S, p]
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hK : convexHull ℝ S = Metric.closedBall 0 1 := by
    refine le_antisymm (convexHull_min Metric.sphere_subset_closedBall (convex_closedBall 0 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) =
          (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • (-EuclideanSpace.single 0 1) := by
        simp [smul_neg]
      rw [h0]
      exact convex_convexHull ℝ S (subset_convexHull ℝ S (by simp [S, he0]))
        (subset_convexHull ℝ S (by simp [S, he0])) (by norm_num) (by norm_num) (by norm_num)
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set u : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      have huS : u ∈ S := by simp [S, hu]
      have hnuS : -u ∈ S := by simp [S, hu]
      have hx_eq : x = ((1 + ‖x‖) / 2) • u + ((1 - ‖x‖) / 2) • (-u) := by
        dsimp [u]
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
        have hcoef : (1 + ‖x‖) / 2 - (1 - ‖x‖) / 2 = ‖x‖ := by ring
        rw [hcoef, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      rw [hx_eq]
      exact convex_convexHull ℝ S (subset_convexHull ℝ S huS) (subset_convexHull ℝ S hnuS)
        (by linarith [norm_nonneg x]) (by linarith) (by ring)
  have hp : p ∈ interior (convexHull ℝ S) := by
    rw [hK, interior_closedBall 0 one_ne_zero, Metric.mem_ball, dist_self]
    norm_num
  have hdiam : Metric.diam S = 2 := by
    refine le_antisymm ?_ ?_
    · calc Metric.diam S
        _ ≤ Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
          Metric.diam_mono Metric.sphere_subset_closedBall Metric.isBounded_closedBall
        _ ≤ 2 := by simpa using Metric.diam_closedBall (zero_le_one : (0 : ℝ) ≤ 1)
    · have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := by simp [S, he0]
      have h2 : -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := by simp [S, he0]
      have hd := Metric.dist_le_diam_of_mem hS h1 h2
      have hdist : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
          Real.norm_of_nonneg (by norm_num), he0, mul_one]
      linarith
  have hfr : frontier (convexHull ℝ S) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [hK, frontier_closedBall 0 one_ne_zero]
  have hinf : Metric.infDist p (frontier (convexHull ℝ S)) = 1 := by
    rw [hfr]
    refine le_antisymm ?_ ?_
    · have hpt : EuclideanSpace.single 0 1 ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp
      calc Metric.infDist p (Metric.sphere 0 1)
        _ ≤ dist p (EuclideanSpace.single 0 1) := Metric.infDist_le_dist_of_mem hpt
        _ = 1 := by simp [p, dist_zero_left]
    · have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      rw [Metric.le_infDist hne]
      intro y hy
      rw [Metric.mem_sphere, dist_zero_right] at hy
      dsimp [p]
      rw [dist_comm, dist_zero_right]
      exact hy.ge
  have hRstar :
      (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) = 2 := by
    rw [hdiam, hinf]
    norm_num
  have hR :
      (Metric.diam S) ^ 2 / (2 * Metric.infDist p (frontier (convexHull ℝ S))) +
        Metric.diam S = 4 := by
    rw [hRstar, hdiam]
    norm_num
  have h1 : (Metric.closedBall ((3 : ℝ) • EuclideanSpace.single 0 1) 3 ∩ S).Nonempty := by
    refine theorem_1 hS hp (by rw [hRstar]; norm_num) ?_
    rw [frontier_closedBall _ (by norm_num), Metric.mem_sphere, dist_zero_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), he0, mul_one]
  have h2 : (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 5 ∩ S).Nonempty := by
    refine theorem_2 hS hp (by rw [hR]; norm_num) ?_
    rw [Metric.mem_closedBall, dist_zero_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), he0, mul_one]
    norm_num
  exact ⟨hS, hpS, hp, hdiam, hinf, hRstar, hR, h1, h2⟩

end Witnesses

end Papers.horn_theorem_convex_hulls_1969
