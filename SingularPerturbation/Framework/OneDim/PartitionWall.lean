/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.TransmissionWeakComparison

/-! Finite partitions and the weighted exponential perturbation. Only indices through `n`
are used. Each hinge adds one unit of weighted exponential slope starting at its knot. -/

set_option autoImplicit false

namespace M7a1D.Transmission.Piecewise

open Set Filter
open scoped Topology

noncomputable section

structure Grid (D : Domain1D) where
  n : ℕ
  pos : 0 < n
  t : ℕ → ℝ
  first : t 0 = D.a
  last : t n = D.b
  step : ∀ i, i < n → t i < t (i + 1)

variable {D : Domain1D} (p : Grid D)

def Grid.cell (i : ℕ) := Icc (p.t i) (p.t (i + 1))
def Grid.inside (i : ℕ) := Ioo (p.t i) (p.t (i + 1))

theorem Grid.mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.n) : p.t i ≤ p.t j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (p.step k hj).le

theorem Grid.bounds {i : ℕ} (hi : i < p.n) : D.a ≤ p.t i ∧ p.t (i + 1) ≤ D.b := by
  rw [← p.first, ← p.last]
  exact ⟨p.mono (Nat.zero_le i) hi.le, p.mono hi le_rfl⟩

theorem Grid.subset {i : ℕ} (hi : i < p.n) : p.cell i ⊆ D.closed :=
  Icc_subset_Icc (p.bounds hi).1 (p.bounds hi).2

theorem Grid.openSubset {i : ℕ} (hi : i < p.n) : p.inside i ⊆ D.interior :=
  Ioo_subset_Ioo (p.bounds hi).1 (p.bounds hi).2

theorem Grid.locate {x : ℝ} (hx : x ∈ D.interior) :
    ∃ i, i < p.n ∧ p.t i < x ∧ x ≤ p.t (i + 1) := by
  have h : ∃ k, x ≤ p.t k := ⟨p.n, p.last.symm ▸ hx.2.le⟩
  have hle := Nat.find_min' h (m := p.n) (by rw [p.last]; exact hx.2.le)
  have he := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e, p.first] at he; exact (hx.1.not_ge he).elim
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (Nat.find_min h (show i < Nat.find h by omega)), ?_⟩
    rwa [e] at he

theorem Grid.end_eq : p.t (p.n - 1 + 1) = D.b := by
  rw [Nat.sub_add_cancel p.pos, p.last]

/-- Closed-cell piecewise continuity on a single function automatically implies continuity on
the entire closed domain, since adjacent closed cells share the internal knot. -/
theorem Grid.continuousOn_of_piecewise {f : ℝ → ℝ}
    (hf : ∀ i, i < p.n → ContinuousOn f (p.cell i)) : ContinuousOn f D.closed := by
  have hprefix : ∀ k, 0 < k → k ≤ p.n → ContinuousOn f (Icc (p.t 0) (p.t k)) := by
    intro k hk0 hkn
    induction k with
    | zero => exact (Nat.lt_irrefl 0 hk0).elim
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact hf 0 p.pos
      · have hmle : m ≤ p.n := by omega
        have hprev := ih hm hmle
        have hcell := hf m (by omega)
        have hunion : Icc (p.t 0) (p.t m) ∪ p.cell m = Icc (p.t 0) (p.t (m + 1)) :=
          Icc_union_Icc_eq_Icc (p.mono (Nat.zero_le m) hmle) (p.step m (by omega)).le
        rw [← hunion]
        exact hprev.union_of_isClosed hcell isClosed_Icc isClosed_Icc
  change ContinuousOn f (Icc D.a D.b)
  rw [← p.first, ← p.last]
  exact hprefix p.n p.pos le_rfl

/-- Use a common origin `a` on both sides. -/
def wave (a g x : ℝ) := Real.exp (g * (x - a))
def rise (a g k : ℝ) (s i : ℕ) (x : ℝ) :=
  ((s : ℝ) + ((i : ℝ) + 1)) * wave a g x / k

def hill (a g k : ℝ) (s : ℕ) (x : ℝ) :=
  ((s : ℝ) * wave a g x + ∑ j ∈ Finset.range p.n, max (wave a g x - wave a g (p.t j)) 0) / (g * k)

def wall (a g k : ℝ) (s : ℕ) (c x : ℝ) := hill p a g k s x - hill p a g k s D.b + c

variable {a g k c : ℝ} {s i : ℕ}

theorem wave_deriv (a g x : ℝ) : HasDerivAt (wave a g) (wave a g x * g) x := by
  unfold wave
  simpa [id] using (((hasDerivAt_id x).sub_const a).const_mul g).exp

theorem wave_mono (a : ℝ) (hg : 0 < g) : Monotone (wave a g) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h a) hg.le)

theorem rise_deriv (a g k : ℝ) (s i : ℕ) (x : ℝ) :
    HasDerivAt (rise a g k s i) (g * rise a g k s i x) x := by
  unfold rise
  convert (((wave_deriv a g x).const_mul ((s : ℝ) + ((i : ℝ) + 1))).div_const k) using 1
  ring

theorem rise_pos (a g : ℝ) (hk : 0 < k) (s i : ℕ) (x : ℝ) : 0 < rise a g k s i x := by
  unfold rise wave
  positivity

theorem rise_step (a g : ℝ) (hk : 0 < k) (s i : ℕ) (x : ℝ) :
    rise a g k s i x < rise a g k s (i + 1) x := by
  unfold rise
  apply div_lt_div_of_pos_right _ hk
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  push_cast
  linarith

theorem wall_cont (a g k : ℝ) (s : ℕ) (c : ℝ) : Continuous (wall p a g k s c) := by
  unfold wall hill wave
  fun_prop

theorem wall_nonpos (a : ℝ) (hg : 0 < g) (hk : 0 < k) (s : ℕ) (hc : c ≤ 0)
    {x : ℝ} (hx : x ∈ D.closed) : wall p a g k s c x ≤ 0 := by
  have h := wave_mono a hg hx.2
  apply add_nonpos _ hc
  apply sub_nonpos.mpr
  apply div_le_div_of_nonneg_right _ (mul_pos hg hk).le
  exact add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))
    (Finset.sum_le_sum (fun j _ => max_le_max (sub_le_sub_right h _) le_rfl))

/-- Derivative on the *closed cell*, relative to that cell. At a knot the two
adjacent cells use different active sets, including the hinge on the outgoing side. -/
theorem wall_deriv (a : ℝ) (hg : 0 < g) (k : ℝ) (s : ℕ) (c : ℝ) (hi : i < p.n)
    {x : ℝ} (hx : x ∈ p.cell i) :
    HasDerivWithinAt (wall p a g k s c) (rise a g k s i x) (p.cell i) x := by
  have he := (wave_deriv a g x).hasDerivWithinAt (s := p.cell i)
  have hs : HasDerivWithinAt
      (fun y => ∑ j ∈ Finset.range p.n, max (wave a g y - wave a g (p.t j)) 0)
      (∑ j ∈ Finset.range p.n, if j < i + 1 then wave a g x * g else 0) (p.cell i) x := by
    apply HasDerivWithinAt.fun_sum (A := fun j y => max (wave a g y - wave a g (p.t j)) 0)
    intro j hj
    have hj' := Finset.mem_range.mp hj
    split_ifs with h
    · apply (he.sub_const (wave a g (p.t j))).congr_of_mem _ hx
      exact fun _ hy => max_eq_left (sub_nonneg.mpr (wave_mono a hg
        ((p.mono (Nat.le_of_lt_succ h) hi.le).trans hy.1)))
    · apply (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem _ hx
      exact fun _ hy => max_eq_right (sub_nonpos.mpr (wave_mono a hg
        (hy.2.trans (p.mono (le_of_not_gt h) hj'.le))))
  have hf : (Finset.range p.n).filter (fun j => j < i + 1) = Finset.range (i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hw := ((((he.const_mul (s : ℝ)).fun_add hs).div_const (g * k)).sub_const
    (hill p a g k s D.b)).add_const c
  rw [← div_div, ← add_mul, ← mul_assoc, mul_div_cancel_right₀ _ hg.ne', Nat.cast_add,
    Nat.cast_one] at hw
  exact hw

end
end M7a1D.Transmission.Piecewise
