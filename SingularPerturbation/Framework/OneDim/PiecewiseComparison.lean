/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.PartitionWall

/-! Weak comparison with finitely many internal knots on each material.
No differentiability of the slope at knots, nor continuity of second derivatives.
Adapted in part from `TransmissionWeakComparison.lean` (maximum tests). -/

set_option autoImplicit false

namespace M7a1D.Transmission.Piecewise

open Set Filter
open scoped Topology

noncomputable section

variable {D L R : Domain1D} {p : Grid D}

/-- `lo i` and `hi i` are the slopes at the left and right ends of cell i,
both oriented in the direction of increasing x. -/
structure Side (p : Grid D) where
  f : ℝ → ℝ
  cont : ContinuousOn f D.closed
  diff : ∀ i, i < p.n → ∀ x ∈ p.inside i, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  atLo : ∀ i, i < p.n → HasDerivWithinAt f (lo i) (p.cell i) (p.t i)
  atHi : ∀ i, i < p.n → HasDerivWithinAt f (hi i) (p.cell i) (p.t (i + 1))
  glue : ∀ i, i + 1 < p.n → hi i = lo (i + 1)

def ordered (C : EllipticSide D) (u v : Side p) := ∀ i, i < p.n → ∀ x ∈ p.inside i,
  C.residual x (u.f x) (deriv u.f x) (deriv (deriv u.f) x) ≤
  C.residual x (v.f x) (deriv v.f x) (deriv (deriv v.f) x)

def jump {l : Grid L} {r : Grid R} (P : Problem L R) (u : Side l) (w : Side r) :=
  P.weightR * w.lo 0 - P.weightL * u.hi (l.n - 1)

theorem sign_lo {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivWithinAt f d (Icc a b) a) (hm : IsMaxOn f (Icc a b) a) : d ≤ 0 := by
  have hseg : segment ℝ a b ⊆ Icc a b := by rw [segment_eq_Icc hab.le]
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (b - a) * d ≤ 0 at h
  exact nonpos_of_mul_nonpos_right h (sub_pos.mpr hab)

theorem sign_hi {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivWithinAt f d (Icc a b) b) (hm : IsMaxOn f (Icc a b) b) : 0 ≤ d := by
  have hseg : segment ℝ b a ⊆ Icc a b := by rw [segment_symm, segment_eq_Icc hab.le]
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (a - b) * d ≤ 0 at h
  by_contra! hneg
  exact h.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hab) hneg)

/-- `y` is only required to be a derivative inside the open cell. -/
theorem max_test {f y : ℝ → ℝ} {a b x z : ℝ} (hx : x ∈ Ioo a b)
    (hm : IsMaxOn f (Icc a b) x) (hf : ContinuousOn f (Icc a b))
    (hy : ∀ w ∈ Ioo a b, HasDerivAt f (y w) w) (hz : HasDerivAt y z x) :
    y x = 0 ∧ z ≤ 0 := by
  have hloc : IsLocalMax f x := hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hdx := hloc.hasDerivAt_eq_zero (hy x hx)
  refine ⟨hdx, ?_⟩
  by_contra! hpos
  have hs := hz.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hnear : ∀ᶠ w in 𝓝[>] x, 0 < slope y x w := hs.eventually (Ioi_mem_nhds hpos)
  obtain ⟨q, hq, hsl⟩ := (nhdsGT_basis x).eventually_iff.mp hnear
  obtain ⟨w, hxw, hw⟩ := exists_between (lt_min hq hx.2)
  obtain ⟨hwq, hwb⟩ := lt_min_iff.mp hw
  have hsub := Icc_subset_Icc hx.1.le hwb.le
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f y hxw (hf.mono hsub)
    (fun t ht => hy t ⟨hx.1.trans ht.1, ht.2.trans hwb⟩)
  have htpos := hsl (show t ∈ Ioo x q from ⟨ht.1, ht.2.trans hwq⟩)
  rw [slope_def_field, hdx, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr ht.1), he] at htpos
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm (show w ∈ Icc a b from
    ⟨hx.1.le.trans hxw.le, hwb.le⟩))) (sub_nonneg.mpr hxw.le)).not_gt htpos

/-- The strict, perturbed profile. Slopes at adjacent cells need not agree. -/
structure Strict (p : Grid D) (C : EllipticSide D) (f : ℝ → ℝ) where
  cont : ContinuousOn f D.closed
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  atLo : ∀ i, i < p.n → HasDerivWithinAt f (lo i) (p.cell i) (p.t i)
  atHi : ∀ i, i < p.n → HasDerivWithinAt f (hi i) (p.cell i) (p.t (i + 1))
  up : ∀ i, i + 1 < p.n → hi i < lo (i + 1)
  test : ∀ i, i < p.n → ∀ x ∈ p.inside i, ∃ y : ℝ → ℝ, ∃ z : ℝ,
    (∀ w ∈ p.inside i, HasDerivAt f (y w) w) ∧ HasDerivAt y z x ∧ C.residual x (f x) (y x) z < 0

variable {C : EllipticSide D} {f : ℝ → ℝ}

theorem Strict.bound (F : Strict p C f) :
    ∀ x ∈ D.closed, f x ≤ max 0 (max (f D.a) (f D.b)) := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr D.hab.le) F.cont
  intro t ht
  apply (hm ht).trans
  by_contra! h
  have ha : f D.a < f x := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt h)
  have hb : f D.b < f x := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt h)
  have hx' : x ∈ D.interior := ⟨lt_of_le_of_ne hx.1 (fun e => ha.ne (congrArg f e)),
    lt_of_le_of_ne hx.2 (fun e => hb.ne (congrArg f e.symm))⟩
  obtain ⟨i, hi, hl, hr⟩ := p.locate hx'
  have hcell : IsMaxOn f (p.cell i) x := fun _ h' => hm (p.subset hi h')
  rcases hr.eq_or_lt with he | he
  · subst x
    have hj : i + 1 < p.n := lt_of_le_of_ne hi (fun e => hx'.2.ne (by rw [e, p.last]))
    have hnext : IsMaxOn f (p.cell (i + 1)) (p.t (i + 1)) := fun _ h' => hm (p.subset hj h')
    exact (F.up i hj).not_ge ((sign_lo (p.step _ hj) (F.atLo _ hj) hnext).trans
      (sign_hi (p.step _ hi) (F.atHi _ hi) hcell))
  · obtain ⟨y, z, hy, hz, hres⟩ := F.test i hi x ⟨hl, he⟩
    obtain ⟨h0, h2⟩ := max_test ⟨hl, he⟩ hcell (F.cont.mono (p.subset hi)) hy hz
    have hB := mul_nonneg (C.reaction_nonneg x hx') ((le_max_left _ _).trans_lt h).le
    rw [EllipticSide.residual, h0, mul_zero, sub_zero] at hres
    exact hres.not_ge (add_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr C.diffusion_pos.le) h2) hB)

theorem Strict.start (F : Strict p C f) (hm : IsMaxOn f D.closed D.a) : F.lo 0 ≤ 0 := by
  rw [← p.first] at hm
  exact sign_lo (p.step 0 p.pos) (F.atLo 0 p.pos) (fun _ hx => hm (p.subset p.pos hx))

theorem Strict.finish (F : Strict p C f) (hm : IsMaxOn f D.closed D.b) : 0 ≤ F.hi (p.n - 1) := by
  have hi : p.n - 1 < p.n := Nat.sub_lt p.pos zero_lt_one
  rw [← p.end_eq] at hm
  exact sign_hi (p.step _ hi) (F.atHi _ hi) (fun _ hx => hm (p.subset hi hx))

theorem strict_compare {l : Grid L} {r : Grid R} {P : Problem L R} {u w : ℝ → ℝ}
    (F : Strict l P.left u) (G : Strict r P.right w)
    (ha : u L.a ≤ 0) (hb : w R.b ≤ 0) (hd : u L.b = w R.a)
    (hj : P.weightL * F.hi (l.n - 1) < P.weightR * G.lo 0) :
    (∀ x ∈ L.closed, u x ≤ 0) ∧ ∀ x ∈ R.closed, w x ≤ 0 := by
  have hL : ∀ x ∈ L.closed, u x ≤ max 0 (u L.b) := by
    intro x hx
    simpa only [← max_assoc, max_eq_left ha] using F.bound x hx
  have hR : ∀ x ∈ R.closed, w x ≤ max 0 (w R.a) := by
    intro x hx
    simpa only [max_comm (w R.a) (w R.b), ← max_assoc, max_eq_left hb] using G.bound x hx
  have h : u L.b ≤ 0 := by
    by_contra! ht
    have hl := F.finish (fun _ hx => (hL _ hx).trans (max_eq_right ht.le).le)
    have hr := G.start (fun _ hx => (hR _ hx).trans (max_eq_right (hd ▸ ht.le)).le)
    exact hj.not_ge ((mul_nonpos_of_nonneg_of_nonpos P.weightR_pos.le hr).trans
      (mul_nonneg P.weightL_pos.le hl))
  simpa only [← hd, max_eq_left h] using And.intro hL hR

theorem rate (C : EllipticSide D) : ∃ g : ℝ, 0 < g ∧ ∀ x ∈ D.interior, |C.drift x| < C.diffusion * g := by
  obtain ⟨A, hA⟩ := C.drift_bounded
  refine ⟨|A| / C.diffusion + 1, add_pos_of_nonneg_of_pos
    (div_nonneg (abs_nonneg _) C.diffusion_pos.le) zero_lt_one, fun x hx => ?_⟩
  rw [mul_add, mul_div_cancel₀ _ C.diffusion_pos.ne', mul_one]
  exact ((hA x hx).trans (le_abs_self A)).trans_lt (lt_add_of_pos_right _ C.diffusion_pos)

def pert (u v : Side p) (a g k : ℝ) (s : ℕ) (c δ x : ℝ) :=
  u.f x - v.f x + δ * wall p a g k s c x

def makeStrict (u v : Side p) (h : ordered C u v) (a : ℝ) {g k : ℝ} (hg : 0 < g)
    (hdom : ∀ x ∈ D.interior, |C.drift x| < C.diffusion * g) (hk : 0 < k)
    (s : ℕ) {c δ : ℝ} (hc : c ≤ 0) (hδ : 0 < δ) : Strict p C (pert u v a g k s c δ) where
  cont := (u.cont.sub v.cont).add (continuousOn_const.mul (wall_cont p a g k s c).continuousOn)
  lo i := u.lo i - v.lo i + δ * rise a g k s i (p.t i)
  hi i := u.hi i - v.hi i + δ * rise a g k s i (p.t (i + 1))
  atLo i hi := ((u.atLo i hi).fun_sub (v.atLo i hi)).fun_add
    ((wall_deriv p a hg k s c hi (left_mem_Icc.mpr (p.step i hi).le)).const_mul δ)
  atHi i hi := ((u.atHi i hi).fun_sub (v.atHi i hi)).fun_add
    ((wall_deriv p a hg k s c hi (right_mem_Icc.mpr (p.step i hi).le)).const_mul δ)
  up i hi := by
    rw [u.glue i hi, v.glue i hi]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (rise_step a g hk s i _) hδ) _
  test i hi x hx := by
    let y := fun w => deriv u.f w - deriv v.f w + δ * rise a g k s i w
    refine ⟨y, deriv (deriv u.f) x - deriv (deriv v.f) x + δ * (g * rise a g k s i x), ?_, ?_, ?_⟩
    · intro w hw
      have hd := (wall_deriv p a hg k s c hi (Ioo_subset_Icc_self hw)).hasDerivAt
        (Icc_mem_nhds hw.1 hw.2)
      exact (((u.diff i hi w hw).1.hasDerivAt).fun_sub (v.diff i hi w hw).1.hasDerivAt).fun_add
        (hd.const_mul δ)
    · exact (((u.diff i hi x hx).2.hasDerivAt).fun_sub (v.diff i hi x hx).2.hasDerivAt).fun_add
        ((rise_deriv a g k s i x).const_mul δ)
    · have hD := p.openSubset hi hx
      have hd : 0 < C.diffusion * g + C.drift x := by
        linarith only [neg_abs_le (C.drift x), hdom x hD]
      have hn := mul_pos hδ (mul_pos hd (rise_pos a g hk s i x))
      have hb := mul_nonpos_of_nonneg_of_nonpos hδ.le (mul_nonpos_of_nonneg_of_nonpos
        (C.reaction_nonneg x hD) (wall_nonpos p a hg hk s hc (Ioo_subset_Icc_self hD)))
      have hres := h i hi x hx
      unfold EllipticSide.residual at hres ⊢
      unfold pert y
      linarith only [hn, hb, hres]

theorem unperturb {u v w : ℝ} (h : ∀ δ : ℝ, 0 < δ → u - v + δ * w ≤ 0) : u ≤ v := by
  have hc : Continuous (fun δ : ℝ => u - v + δ * w) := by fun_prop
  have hh := le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0))
    (b := 0) (eventually_mem_nhdsWithin.mono (fun δ hδ => h δ hδ))
  simpa [sub_nonpos] using hh

/-- Finite-partition weak comparison. No strict sign, internal order, or perturbation
is requested of the caller. The only inter-material derivative test is `hJ`. -/
theorem comparison {l : Grid L} {r : Grid R} (P : Problem L R)
    (u v : Side l) (w z : Side r) (hu : u.f L.b = w.f R.a) (hv : v.f L.b = z.f R.a)
    (ha : u.f L.a ≤ v.f L.a) (hb : w.f R.b ≤ z.f R.b)
    (hL : ordered P.left u v) (hR : ordered P.right w z) (hJ : jump P v z ≤ jump P u w) :
    (∀ x ∈ L.closed, u.f x ≤ v.f x) ∧ ∀ x ∈ R.closed, w.f x ≤ z.f x := by
  obtain ⟨gL, hl, hl'⟩ := rate P.left
  obtain ⟨gR, _, hr'⟩ := rate P.right
  let g := max gL gR
  have hg : 0 < g := hl.trans_le (le_max_left _ _)
  have hlD : ∀ x ∈ L.interior, |P.left.drift x| < P.left.diffusion * g := fun x hx =>
    (hl' x hx).trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) P.left.diffusion_pos.le)
  have hrD : ∀ x ∈ R.interior, |P.right.drift x| < P.right.diffusion * g := fun x hx =>
    (hr' x hx).trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) P.right.diffusion_pos.le)
  let c := wall r L.a g P.weightR l.n 0 R.a
  have hc : c ≤ 0 := wall_nonpos r L.a hg P.weightR_pos l.n le_rfl ⟨le_rfl, R.hab.le⟩
  have hall (δ : ℝ) (hδ : 0 < δ) :
      (∀ x ∈ L.closed, pert u v L.a g P.weightL 0 c δ x ≤ 0) ∧
      ∀ x ∈ R.closed, pert w z L.a g P.weightR l.n 0 δ x ≤ 0 := by
    let F := makeStrict u v hL L.a hg hlD P.weightL_pos 0 hc hδ
    let G := makeStrict w z hR L.a hg hrD P.weightR_pos l.n (le_refl 0) hδ
    apply strict_compare (P := P) F G
    · exact add_nonpos (sub_nonpos.mpr ha) (mul_nonpos_of_nonneg_of_nonpos hδ.le
        (wall_nonpos l L.a hg P.weightL_pos 0 hc ⟨le_rfl, L.hab.le⟩))
    · exact add_nonpos (sub_nonpos.mpr hb) (mul_nonpos_of_nonneg_of_nonpos hδ.le
        (wall_nonpos r L.a hg P.weightR_pos l.n le_rfl ⟨R.hab.le, le_rfl⟩))
    · simp only [pert, hu, hv, wall, sub_self, zero_add, c]
    · have hs : P.weightL * rise L.a g P.weightL 0 (l.n - 1) (l.t (l.n - 1 + 1)) <
          P.weightR * rise L.a g P.weightR l.n 0 (r.t 0) := by
        rw [l.end_eq, r.first, P.interface_eq]
        unfold rise
        rw [mul_div_cancel₀ _ P.weightL_pos.ne', mul_div_cancel₀ _ P.weightR_pos.ne']
        apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
        rw [Nat.cast_sub l.pos]
        push_cast
        linarith
      have hh := mul_lt_mul_of_pos_left hs hδ
      change P.weightL * (u.hi (l.n - 1) - v.hi (l.n - 1) + δ * rise _ _ _ _ _ _) <
        P.weightR * (w.lo 0 - z.lo 0 + δ * rise _ _ _ _ _ _)
      unfold jump at hJ
      linarith only [hh, hJ]
  exact ⟨fun x hx => unperturb (fun δ hδ => (hall δ hδ).1 x hx),
    fun x hx => unperturb (fun δ hδ => (hall δ hδ).2 x hx)⟩

end
end M7a1D.Transmission.Piecewise
