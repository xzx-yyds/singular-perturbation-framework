/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

/-!
# Concrete nonlinear annulus examples and hard negative tests
-/

set_option autoImplicit false

namespace NonlinearAnnulusAsymptoticsExample

open M6a2D M6a2D.NonlinearAnnulus M7a1D Set Real
open M6a2D.Nonlinear2D hiding balancedComposite balancedCompositeJet balancedK1 balancedK2 balancedResidual balancedUx balancedUxx balancedUy balancedUyy quasiBarrier quasiBarrierJet quasiCE quasiComposite quasiGamma quasiJ1 quasiJ2 quasiJet quasiM0 quasiM1 quasiM1Const quasiMarginConst quasiResidual semilinearResidual strongBarrier strongBarrierJet strongComposite strongCompositeJet strongGamma strongJ1 strongJ2 strongM0 strongM1 totalB totalF
open Function hiding eval
open scoped Topology ContDiff BigOperators

noncomputable section

abbrev exAnnulus : Annulus2D where
  r1 := 1
  r2 := 2
  hr1 := by norm_num
  hr12 := by norm_num

abbrev exD : Domain1D := exAnnulus.domR

lemma eval_singleC {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : CC D) {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) (y : ℝ) :
    eval (singleC (q := q) (D := D) m f) x y =
      f ⟨x, hx⟩ * Real.cos ((m : ℝ) * y) := by
  unfold eval
  rw [dite_eq_left hx]
  simpa only [evalCLM_apply] using evalCLM_singleC (q := q) (D := D) m f ⟨x, hx⟩ y

lemma eval_singleS {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : CC D) {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) (y : ℝ) :
    eval (singleS (q := q) (D := D) m f) x y =
      f ⟨x, hx⟩ * Real.sin ((m : ℝ) * y) := by
  unfold eval
  rw [dite_eq_left hx]
  simpa only [evalCLM_apply] using evalCLM_singleS (q := q) (D := D) m f ⟨x, hx⟩ y

lemma eval_singleC_out {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : CC D) {x : ℝ} (hx : x ∉ Set.Icc D.a D.b) (y : ℝ) :
    eval (singleC (q := q) (D := D) m f) x y = 0 := by
  unfold eval
  rw [dite_eq_right hx]

/-- Classical strip jet for a separated product `f(x) g(y)`. -/
def stripJetSep {S : Strip2D} (f f' f'' : ℝ → ℝ)
    (hf1 : ∀ x, HasDerivAt f (f' x) x)
    (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (g g' g'' : ℝ → ℝ)
    (hg1 : ∀ y, HasDerivAt g (g' y) y)
    (hg2 : ∀ y, HasDerivAt g' (g'' y) y)
    (hper : Periodic g S.periodY) :
    StripEllipticJet2D S (fun x y => f x * g y) where
  ux x y := f' x * g y
  uxx x y := f'' x * g y
  uy x y := f x * g' y
  uyy x y := f x * g'' y
  dx x y _ := (hf1 x).mul_const (g y)
  dxx x y _ := (hf2 x).mul_const (g y)
  dy x y _ := (hg1 y).const_mul (f x)
  dyy x y _ := (hg2 y).const_mul (f x)
  left y := ((hf1 S.domX.a).mul_const (g y)).hasDerivWithinAt
  right y := ((hf1 S.domX.b).mul_const (g y)).hasDerivWithinAt
  continuousOn := by
    have hf : Continuous f :=
      continuous_iff_continuousAt.mpr fun x => (hf1 x).continuousAt
    have hg : Continuous g :=
      continuous_iff_continuousAt.mpr fun y => (hg1 y).continuousAt
    have hfst : Continuous (fun p : ℝ × ℝ => f p.1) := hf.comp continuous_fst
    have hsnd : Continuous (fun p : ℝ × ℝ => g p.2) := hg.comp continuous_snd
    exact (hfst.mul hsnd).continuousOn
  periodicY x _ y := congrArg (fun t => f x * t) (hper y)

def constCM (c : ℝ) : CC exD :=
  ContinuousMap.const (Set.Icc exD.a exD.b) c

def b3Fun (x : ℝ) : ℝ := 7 / 20 + 3 / 10 * (x - 1)

def b3CM : CC exD :=
  closedMap (D := exD) (f := b3Fun) (by
    have h : Continuous b3Fun := by
      unfold b3Fun
      fun_prop
    exact h.continuousOn)

lemma b3CM_apply (x : Set.Icc exD.a exD.b) :
    b3CM x = 7 / 20 + 3 / 10 * ((x : ℝ) - 1) := by
  have hcont : Continuous b3Fun := by unfold b3Fun; fun_prop
  change closedMap (D := exD) (f := b3Fun) hcont.continuousOn x = _
  rw [closedMap_apply]
  rfl

def balancedBoundary : BoundaryModes 2 exD where
  lC := fun k => if k = 1 then 1 / 32 else 0
  lS := fun _ => 0
  rC := fun _ => 0
  rS := fun k => if k = 1 then 1 / 32 else 0
  summable := by
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.2]

lemma bdyNorm_balanced : bdyNorm balancedBoundary = 1 / 4 := by
  unfold bdyNorm
  rw [tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [balancedBoundary, weight]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [balancedBoundary, hk.2]

lemma bdyLeft_balanced (y : ℝ) :
    bdyLeftFun balancedBoundary y = (1 / 32) * Real.cos y := by
  unfold bdyLeftFun
  rw [tsum_eq_single 1]
  · simp [balancedBoundary]
  · intro k hk
    simp [balancedBoundary, hk]

lemma bdyRight_balanced (y : ℝ) :
    bdyRightFun balancedBoundary y = (1 / 32) * Real.sin y := by
  unfold bdyRightFun
  rw [tsum_eq_single 1]
  · simp [balancedBoundary]
  · intro k hk
    simp [balancedBoundary, hk]

/-- Strong boundary data: left zero, right `1/16 + sin y / 64`. -/
def strongBoundary : BoundaryModes 2 exD where
  lC := fun _ => 0
  lS := fun _ => 0
  rC := fun k => if k = 0 then 1 / 16 else 0
  rS := fun k => if k = 1 then 1 / 64 else 0
  summable := by
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]

lemma bdyNorm_strong : bdyNorm strongBoundary = 1 / 8 := by
  unfold bdyNorm
  rw [tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [strongBoundary, weight]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [strongBoundary, hk.1, hk.2]

lemma bdyLeft_strong (y : ℝ) :
    bdyLeftFun strongBoundary y = 0 := by
  unfold bdyLeftFun
  simp [strongBoundary]

lemma bdyRight_strong (y : ℝ) :
    bdyRightFun strongBoundary y =
      1 / 16 + (1 / 64) * Real.sin y := by
  unfold bdyRightFun
  rw [tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [strongBoundary]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [strongBoundary, hk.1, hk.2]

lemma hasDerivAt_div_sqrt {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hgpos : 0 < g x) :
    HasDerivAt (fun z => f z / Real.sqrt (g z))
      (f' / Real.sqrt (g x) - f x * (g' / (2 * Real.sqrt (g x))) / g x) x := by
  have hsqrt : HasDerivAt (fun z => Real.sqrt (g z)) (g' / (2 * Real.sqrt (g x))) x := by
    have hs := (Real.hasDerivAt_sqrt hgpos.ne').comp x hg
    have hder : 1 / (2 * Real.sqrt (g x)) * g' = g' / (2 * Real.sqrt (g x)) := by ring_nf
    exact hs.congr_deriv hder
  have hdiv := hf.div hsqrt (Real.sqrt_ne_zero'.mpr hgpos)
  have hd : (f' * Real.sqrt (g x) - f x * (g' / (2 * Real.sqrt (g x)))) /
      Real.sqrt (g x) ^ 2 =
      f' / Real.sqrt (g x) - f x * (g' / (2 * Real.sqrt (g x))) / g x := by
    have hs2 : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgpos.le
    have hsne : Real.sqrt (g x) ≠ 0 := Real.sqrt_ne_zero'.mpr hgpos
    have hgne : g x ≠ 0 := ne_of_gt hgpos
    field_simp [hsne, hgne]
    ring_nf
    rw [hs2]
    ring_nf
  exact hdiv.congr_deriv hd

def prof (lam mu A xi : ℝ) : ℝ :=
  A * Real.exp (-lam * xi) / Real.sqrt (1 + (mu / lam) * A^2 * (1 - Real.exp (-2 * lam * xi)))

lemma prof_Q_pos {lam mu A xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hxi : 0 ≤ xi) :
    0 < 1 + (mu / lam) * A^2 * (1 - Real.exp (-2 * lam * xi)) := by
  have hq : 0 ≤ mu / lam := div_nonneg hmu.le hlam.le
  have hA2 : 0 ≤ A^2 := sq_nonneg A
  have hexp : Real.exp (-2 * lam * xi) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * lam * xi := mul_nonneg (mul_nonneg (by norm_num) hlam.le) hxi
    linarith
  have h1 : 0 ≤ (mu / lam) * A^2 * (1 - Real.exp (-2 * lam * xi)) :=
    mul_nonneg (mul_nonneg hq hA2) (sub_nonneg.mpr hexp)
  linarith

lemma prof_deriv_xi {lam mu A xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hxi : 0 ≤ xi) :
    HasDerivAt (fun z => prof lam mu A z)
      (-lam * prof lam mu A xi - mu * (prof lam mu A xi)^3) xi := by
  let Q : ℝ → ℝ := fun z => 1 + (mu / lam) * A^2 * (1 - Real.exp (-2 * lam * z))
  have he : HasDerivAt (fun z => Real.exp (-lam * z)) (-lam * Real.exp (-lam * xi)) xi := by
    have h := (((hasDerivAt_id xi).const_mul (-lam)).exp)
    have h' : HasDerivAt (fun z => Real.exp (-lam * z))
        (Real.exp (-lam * xi) * (-lam)) xi := by
      simpa only [id_eq, mul_one] using h
    exact h'.congr_deriv (by ring_nf)
  have h2e : HasDerivAt (fun z => Real.exp (-2 * lam * z))
      (-2 * lam * Real.exp (-2 * lam * xi)) xi := by
    have h := (((hasDerivAt_id xi).const_mul (-2 * lam)).exp)
    have h' : HasDerivAt (fun z => Real.exp (-2 * lam * z))
        (Real.exp (-2 * lam * xi) * (-2 * lam)) xi := by
      simpa only [id_eq, mul_one] using h
    exact h'.congr_deriv (by ring_nf)
  have h1 : HasDerivAt (fun z => 1 - Real.exp (-2 * lam * z))
      (2 * lam * Real.exp (-2 * lam * xi)) xi := by
    have h := h2e.const_sub 1
    exact h.congr_deriv (by ring_nf)
  have h2 : HasDerivAt (fun z => 1 + (mu / lam) * A^2 * (1 - Real.exp (-2 * lam * z)))
      ((mu / lam) * A^2 * (2 * lam * Real.exp (-2 * lam * xi))) xi := by
    have h := (h1.const_mul ((mu / lam) * A^2)).const_add 1
    exact h.congr_deriv (by ring_nf)
  have hQ : HasDerivAt Q ((mu / lam) * A^2 * (2 * lam * Real.exp (-2 * lam * xi))) xi := h2
  have hQpos : 0 < Q xi := prof_Q_pos hlam hmu hxi
  have hf : HasDerivAt (fun z => A * Real.exp (-lam * z))
      (A * (-lam * Real.exp (-lam * xi))) xi := he.const_mul A
  have hroot := hasDerivAt_div_sqrt hf hQ hQpos
  have hfun : prof lam mu A = (fun z => (A * Real.exp (-lam * z)) / Real.sqrt (Q z)) := by
    funext z; rfl
  rw [hfun]
  convert hroot using 1
  dsimp only
  have hsne : Real.sqrt (Q xi) ≠ 0 := Real.sqrt_ne_zero'.mpr hQpos
  have hQne : Q xi ≠ 0 := ne_of_gt hQpos
  have hs2 : Real.sqrt (Q xi) ^ 2 = Q xi := Real.sq_sqrt hQpos.le
  have he2 : Real.exp (-2 * lam * xi) = Real.exp (-(lam * xi)) ^ 2 := by
    have harg : -2 * lam * xi = (-lam * xi) + (-lam * xi) := by ring_nf
    rw [harg, Real.exp_add]
    ring_nf
  dsimp only [Q] at hs2 hsne hQne ⊢
  rw [he2] at hs2 hsne hQne ⊢
  field_simp [hsne, hQne, hlam.ne', hmu.ne', Real.exp_ne_zero]
  set Den : ℝ := lam + A ^ 2 * mu * (1 - Real.exp (-(lam * xi)) ^ 2)
  set s : ℝ := Real.sqrt (Den / lam)
  have he2le : Real.exp (-(lam * xi)) ^ 2 ≤ 1 := by
    have hneg : -(lam * xi) ≤ 0 := by nlinarith [mul_nonneg hlam.le hxi]
    have h := Real.exp_le_one_iff.mpr hneg
    have h0 : 0 ≤ Real.exp (-(lam * xi)) := (Real.exp_pos _).le
    nlinarith
  have hDen_pos : 0 < Den := by
    have h1 : 0 ≤ A ^ 2 * mu * (1 - Real.exp (-(lam * xi)) ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg A) hmu.le) (sub_nonneg.mpr he2le)
    linarith
  have hSpos : 0 < Den / lam := div_pos hDen_pos hlam
  have hs2 : s ^ 2 = Den / lam := by
    rw [show s = Real.sqrt (Den / lam) from rfl, Real.sq_sqrt hSpos.le]
  have hsne' : s ≠ 0 := by
    rw [show s = Real.sqrt (Den / lam) from rfl]
    exact Real.sqrt_ne_zero'.mpr hSpos
  change A * (-(lam * s ^ 2) - A ^ 2 * Real.exp (-(lam * xi)) ^ 2 * mu) / s ^ 3 =
    lam * A * (-1 - A ^ 2 * Real.exp (-(lam * xi)) ^ 2 * mu / Den) / s
  have hs3 : s ^ 3 = s * (Den / lam) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, hs2]; ring_nf
  rw [hs2, hs3]
  field_simp [hsne', hlam.ne', hDen_pos.ne']


def profQ (lam mu A xi : ℝ) : ℝ :=
  1 + (mu / lam) * A^2 * (1 - Real.exp (-2 * lam * xi))

def profA1 (lam mu A xi : ℝ) : ℝ :=
  Real.exp (-lam * xi) / (Real.sqrt (profQ lam mu A xi))^3

def profA2 (lam mu A xi : ℝ) : ℝ :=
  Real.exp (-lam * xi) *
    (-(3 * (mu / lam) * (1 - Real.exp (-2 * lam * xi)) * A) /
      (Real.sqrt (profQ lam mu A xi))^5)

lemma prof_eq (lam mu A xi) : prof lam mu A xi = A * Real.exp (-lam*xi) / Real.sqrt (profQ lam mu A xi) := rfl

lemma prof_deriv_A {lam mu A xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hxi : 0 ≤ xi) :
    HasDerivAt (fun a => prof lam mu a xi) (profA1 lam mu A xi) A := by
  let Q : ℝ → ℝ := fun a => profQ lam mu a xi
  have hid2 : HasDerivAt (fun a : ℝ => a ^ 2) (2 * A) A := by
    have h := hasDerivAt_pow 2 A
    convert h using 1
    norm_num
  have hc : 1 - Real.exp (-2 * lam * xi) = 1 - Real.exp (-2 * lam * xi) := rfl
  have hμ2 : HasDerivAt (fun a : ℝ => (mu / lam) * a ^ 2) ((mu / lam) * (2 * A)) A :=
    hid2.const_mul (mu / lam)
  have hmulc : HasDerivAt (fun a : ℝ => (mu / lam) * a ^ 2 * (1 - Real.exp (-2 * lam * xi)))
      ((mu / lam) * (2 * A) * (1 - Real.exp (-2 * lam * xi))) A :=
    hμ2.mul_const (1 - Real.exp (-2 * lam * xi))
  have hQ : HasDerivAt Q ((mu / lam) * (2 * A) * (1 - Real.exp (-2 * lam * xi))) A := by
    have h := hmulc.const_add 1
    simpa only [Q, profQ] using h
  have hQpos : 0 < Q A := prof_Q_pos hlam hmu hxi
  have hf : HasDerivAt (fun a : ℝ => a * Real.exp (-lam * xi)) (Real.exp (-lam * xi)) A := by
    have h := (hasDerivAt_id' A).mul_const (Real.exp (-lam * xi))
    exact h.congr_deriv (by ring_nf)
  have hroot := hasDerivAt_div_sqrt hf hQ hQpos
  have hfun : (fun a => prof lam mu a xi) = (fun a => (a * Real.exp (-lam * xi)) / Real.sqrt (Q a)) := by
    funext a; rfl
  rw [hfun]
  convert hroot using 1
  have hsne : Real.sqrt (Q A) ≠ 0 := Real.sqrt_ne_zero'.mpr hQpos
  have hQne : Q A ≠ 0 := ne_of_gt hQpos
  have hs2 : Real.sqrt (Q A) ^ 2 = Q A := Real.sq_sqrt hQpos.le
  unfold profA1 profQ
  dsimp only [Q] at hsne hQne hs2 ⊢
  field_simp [hsne, hQne, hlam.ne', Real.exp_ne_zero]
  ring_nf
  have harg_eq : lam * lam⁻¹ - mu * A ^ 2 * Real.exp (-(lam * xi * 2)) * lam⁻¹ +
      mu * A ^ 2 * lam⁻¹ = profQ lam mu A xi := by
    unfold profQ
    rw [show -2 * lam * xi = -(lam * xi * 2) by ring_nf]
    field_simp [hlam.ne']
    ring_nf
  have hQrew : Real.exp (-2 * lam * xi) = Real.exp (-(lam * xi * 2)) := by
    congr 1; ring_nf
  rw [harg_eq]
  have hrhs : lam * profQ lam mu A xi - mu * A ^ 2 +
      mu * A ^ 2 * Real.exp (-(lam * xi * 2)) = lam := by
    unfold profQ
    rw [← hQrew]
    field_simp [hlam.ne']
    ring_nf
  rw [hrhs]
  have hlhs : lam * Real.sqrt (profQ lam mu A xi) * profQ lam mu A xi *
      (Real.sqrt (profQ lam mu A xi))⁻¹ ^ 3 = lam := by
    have hs2' := hs2
    field_simp [hsne]
    rw [hs2']
  linarith [hlhs]

lemma prof_deriv_A2 {lam mu A xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hxi : 0 ≤ xi) :
    HasDerivAt (fun a => profA1 lam mu a xi) (profA2 lam mu A xi) A := by
  let Q : ℝ → ℝ := fun a => profQ lam mu a xi
  have hid2 : HasDerivAt (fun a : ℝ => a ^ 2) (2 * A) A := by
    have h := hasDerivAt_pow 2 A
    convert h using 1
    norm_num
  have hμ2 : HasDerivAt (fun a : ℝ => (mu / lam) * a ^ 2) ((mu / lam) * (2 * A)) A :=
    hid2.const_mul (mu / lam)
  have hmulc : HasDerivAt (fun a : ℝ => (mu / lam) * a ^ 2 * (1 - Real.exp (-2 * lam * xi)))
      ((mu / lam) * (2 * A) * (1 - Real.exp (-2 * lam * xi))) A :=
    hμ2.mul_const (1 - Real.exp (-2 * lam * xi))
  have hQ : HasDerivAt Q ((mu / lam) * (2 * A) * (1 - Real.exp (-2 * lam * xi))) A := by
    have h := hmulc.const_add 1
    simpa only [Q, profQ] using h
  have hQpos : 0 < Q A := prof_Q_pos hlam hmu hxi
  have hQne : Q A ≠ 0 := ne_of_gt hQpos
  -- f = e / Q
  have hf : HasDerivAt (fun a => Real.exp (-lam * xi) / Q a)
      (-(Real.exp (-lam * xi) * ((mu / lam) * (2 * A) * (1 - Real.exp (-2 * lam * xi)))) / Q A ^ 2) A := by
    have hc : HasDerivAt (fun _ : ℝ => Real.exp (-lam * xi)) 0 A := hasDerivAt_const A _
    have hdiv := hc.div hQ hQne
    exact hdiv.congr_deriv (by ring_nf)
  have hroot := hasDerivAt_div_sqrt hf hQ hQpos
  have hfun : (fun a => profA1 lam mu a xi) =
      (fun a => (Real.exp (-lam * xi) / Q a) / Real.sqrt (Q a)) := by
    funext a
    unfold profA1 profQ
    dsimp only [Q]
    have hQp := prof_Q_pos hlam hmu hxi (A := a)
    have hsne : Real.sqrt (profQ lam mu a xi) ≠ 0 := Real.sqrt_ne_zero'.mpr hQp
    have hs2 : Real.sqrt (profQ lam mu a xi) ^ 2 = profQ lam mu a xi := Real.sq_sqrt hQp.le
    field_simp [hsne, hQp.ne']
    have harg2 : (lam + mu * a ^ 2 * (1 - Real.exp (-(lam * xi * 2)))) / lam =
        profQ lam mu a xi := by
      unfold profQ
      rw [show -2 * lam * xi = -(lam * xi * 2) by ring_nf]
      field_simp [hlam.ne']
    rw [harg2]
    have hs3 : (Real.sqrt (profQ lam mu a xi)) ^ 3 =
        Real.sqrt (profQ lam mu a xi) * profQ lam mu a xi := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, hs2, pow_one]
      ring_nf
    rw [hs3]
    field_simp [hsne, hQp.ne']
  rw [hfun]
  -- compute derivative equality
  convert hroot using 1
  unfold profA2
  dsimp only [Q] at hQpos hQne ⊢
  have hsne : Real.sqrt (profQ lam mu A xi) ≠ 0 := Real.sqrt_ne_zero'.mpr hQpos
  have hs2 : Real.sqrt (profQ lam mu A xi) ^ 2 = profQ lam mu A xi := Real.sq_sqrt hQpos.le
  rw [show -(Real.exp (-lam * xi) * (mu / lam * (2 * A) * (1 - Real.exp (-2 * lam * xi)))) / profQ lam mu A xi ^ 2 =
      -(Real.exp (-lam * xi) * (mu / lam * (2 * A) * (1 - Real.exp (-2 * lam * xi)))) / profQ lam mu A xi ^ 2 from rfl]
  field_simp [hsne, hQne, hlam.ne', Real.exp_ne_zero]
  ring_nf
  have hs4 : (Real.sqrt (profQ lam mu A xi)) ^ 4 = profQ lam mu A xi ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hs2]
    ring_nf
  rw [hs4]


/-! ### Positive Example 1: balanced nonlinear two-sided Bernoulli layers -/

lemma constCM_apply (c : ℝ) (x : Set.Icc exD.a exD.b) :
    constCM c x = c := rfl

def balF (x : ℝ) : ℝ := (1 / 20) * (x - 1) * (2 - x)
def balF' (x : ℝ) : ℝ := (1 / 20) * (3 - 2 * x)
def balF'' (_x : ℝ) : ℝ := -(1 / 10)

lemma balF_deriv (x : ℝ) : HasDerivAt balF (balF' x) x := by
  have h1 : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt (fun z : ℝ => 2 - z) (-1) x := by
    have h := (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)
    convert h using 1
    · funext z; rfl
    · norm_num
  have hm := (h1.mul h2).const_mul (1 / 20)
  have hfun : balF = fun z : ℝ => (1 / 20) * ((z - 1) * (2 - z)) := by
    funext z; unfold balF; ring
  rw [hfun]
  convert hm using 1
  · unfold balF'; ring

lemma balF'_deriv (x : ℝ) : HasDerivAt balF' (balF'' x) x := by
  have hfun : balF' = fun z : ℝ => (1 / 20) * (3 - 2 * z) := rfl
  rw [hfun]
  have h := (((hasDerivAt_const x (3 : ℝ)).sub
    ((hasDerivAt_id' x).const_mul (2 : ℝ))).const_mul (1 / 20))
  convert h using 1
  unfold balF''; ring

lemma balF_abs_le {x : ℝ} (hx : x ∈ exD.closed) :
    |balF x| ≤ 1 / 80 := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have hnon : 0 ≤ (x - 1) * (2 - x) := mul_nonneg (by linarith) (by linarith)
  have hmax : (x - 1) * (2 - x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((x - 1) - 1 / 2)]
  unfold balF
  rw [abs_of_nonneg (by nlinarith : 0 ≤ (1 / 20) * (x - 1) * (2 - x))]
  nlinarith

lemma balF'_abs_le {x : ℝ} (hx : x ∈ exD.closed) :
    |balF' x| ≤ 1 / 20 := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  unfold balF'
  have h1 : -(1 : ℝ) ≤ 3 - 2 * x := by linarith
  have h2 : 3 - 2 * x ≤ 1 := by linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
  have : |3 - 2 * x| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
  nlinarith

lemma balF''_abs_le (x : ℝ) : |balF'' x| ≤ 1 / 10 := by
  unfold balF''
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]

def balU0Fun (x y : ℝ) : ℝ := balF x * Real.cos y
def balU0Jet : StripEllipticJet2D (exAnnulus.toStrip) balU0Fun :=
  stripJetSep (S := exAnnulus.toStrip)
    balF balF' balF'' balF_deriv balF'_deriv
    Real.cos (fun y => -Real.sin y) (fun y => -Real.cos y)
    (fun y => Real.hasDerivAt_cos y)
    (fun y => by
      have h := (Real.hasDerivAt_sin y).neg
      convert h using 1)
    (by
      intro y
      have hper : (exAnnulus.toStrip).periodY = 2 * Real.pi := rfl
      rw [hper]
      exact Real.cos_periodic y)

def balFCM : CC exD :=
  closedMap (D := exD) (f := balF) (by
    have hf : Continuous balF :=
      continuous_iff_continuousAt.mpr fun x => (balF_deriv x).continuousAt
    exact hf.continuousOn)

lemma balFCM_apply (x : Set.Icc exD.a exD.b) : balFCM x = balF (x : ℝ) := by
  have hf : Continuous balF :=
    continuous_iff_continuousAt.mpr fun x => (balF_deriv x).continuousAt
  change closedMap (D := exD) (f := balF) hf.continuousOn x = _
  exact closedMap_apply hf.continuousOn x

lemma balFCM_norm_le : ‖balFCM‖ ≤ 1 / 80 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x
  rw [Real.norm_eq_abs, balFCM_apply]
  exact balF_abs_le (show (x : ℝ) ∈ exD.closed from x.2)

def balU0Wq : Wq 2 exD := singleC (q := 2) (D := exD) 1 balFCM

lemma eval_balU0Wq {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    eval balU0Wq x y = balU0Fun x y := by
  unfold balU0Wq
  rw [eval_singleC 1 balFCM hx y, balFCM_apply ⟨x, hx⟩]
  have hcos : Real.cos (((1 : ℕ) : ℝ) * y) = Real.cos y := by norm_num
  rw [hcos]
  rfl

lemma norm_balU0Wq_le : ‖balU0Wq‖ ≤ 1 / 20 := by
  unfold balU0Wq
  rw [norm_weighted_singleC]
  have hw : weight 2 1 = 4 := by norm_num [weight]
  rw [hw]
  nlinarith [balFCM_norm_le]

def balBeta (m : ℕ) : Wq 2 exD :=
  if m = 2 then singleC (q := 2) (D := exD) 0 b3CM
  else if m = 4 then singleC (q := 2) (D := exD) 0 (constCM (3 / 100))
  else 0

def balN : Wq 2 exD → Wq 2 exD := polyReaction 5 balBeta
def balNpt (x : ℝ) (_y : ℝ) (z : ℝ) : ℝ :=
  (7 / 20 + 3 / 10 * (x - 1)) * z ^ 3 + (3 / 100) * z ^ 5

def balFdata : Wq 2 exD := balU0Wq + balN balU0Wq

lemma sum_range_five (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range 5, f m) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  norm_num [Finset.sum_range_succ]

lemma norm_b3CM_le : ‖b3CM‖ ≤ 13 / 20 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x
  rw [Real.norm_eq_abs, b3CM_apply]
  have h0 : (1 : ℝ) ≤ (x : ℝ) := x.2.1
  have h1 : (x : ℝ) ≤ 2 := x.2.2
  have hnn : 0 ≤ 7 / 20 + 3 / 10 * ((x : ℝ) - 1) := by linarith
  rw [abs_of_nonneg hnn]
  nlinarith

lemma norm_constCM_le (c : ℝ) : ‖constCM c‖ ≤ |c| := by
  rw [ContinuousMap.norm_le _ (abs_nonneg c)]
  intro x
  rw [Real.norm_eq_abs]
  change |c| ≤ |c|
  exact le_rfl

lemma norm_balBeta_two_le : ‖balBeta 2‖ ≤ 13 / 20 := by
  unfold balBeta
  norm_num
  rw [norm_weighted_singleC]
  have hw : weight 2 0 = 1 := by norm_num [weight]
  rw [hw, one_mul]
  exact norm_b3CM_le

lemma norm_balBeta_four_le : ‖balBeta 4‖ ≤ 3 / 100 := by
  unfold balBeta
  norm_num
  rw [norm_weighted_singleC]
  have hw : weight 2 0 = 1 := by norm_num [weight]
  rw [hw, one_mul]
  have hc : |(3 : ℝ) / 100| = 3 / 100 := by norm_num
  have := norm_constCM_le (3 / 100)
  simpa only [hc] using this

lemma balN_bound_field : ∀ u : Wq 2 exD, ‖u‖ ≤ 1 / 2 →
    ‖balN u‖ ≤ 263 / 3200 := by
  intro u hu
  unfold balN
  have h := polyReaction_norm_le 5 balBeta u hu (by norm_num)
  refine h.trans ?_
  rw [sum_range_five]
  have h0 : balBeta 0 = 0 := by norm_num [balBeta]
  have h1 : balBeta 1 = 0 := by norm_num [balBeta]
  have h3 : balBeta 3 = 0 := by norm_num [balBeta]
  rw [h0, h1, h3]
  simp only [norm_zero, zero_mul, zero_add]
  have h2 := norm_balBeta_two_le
  have h4 := norm_balBeta_four_le
  have ht2 : ‖balBeta 2‖ * (1 / 2 : ℝ) ^ (2 + 1) ≤ (13 / 20) * (1 / 8) := by
    have h := mul_le_mul_of_nonneg_right h2
      (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 + 1) by positivity)
    calc
      ‖balBeta 2‖ * (1 / 2 : ℝ) ^ (2 + 1) ≤
          (13 / 20) * (1 / 2 : ℝ) ^ (2 + 1) := h
      _ = (13 / 20) * (1 / 8) := by norm_num
  have ht4 : ‖balBeta 4‖ * (1 / 2 : ℝ) ^ (4 + 1) ≤ (3 / 100) * (1 / 32) := by
    have h := mul_le_mul_of_nonneg_right h4
      (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 + 1) by positivity)
    calc
      ‖balBeta 4‖ * (1 / 2 : ℝ) ^ (4 + 1) ≤
          (3 / 100) * (1 / 2 : ℝ) ^ (4 + 1) := h
      _ = (3 / 100) * (1 / 32) := by norm_num
  linarith

lemma balN_lip_field :
    ∀ u v : Wq 2 exD, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      ‖balN u - balN v‖ ≤ (159 / 320) * ‖u - v‖ := by
  intro u v hu hv
  unfold balN
  have h := polyReaction_lipschitz 5 balBeta u v hu hv (by norm_num)
  refine h.trans ?_
  rw [sum_range_five]
  have h0 : balBeta 0 = 0 := by norm_num [balBeta]
  have h1 : balBeta 1 = 0 := by norm_num [balBeta]
  have h3 : balBeta 3 = 0 := by norm_num [balBeta]
  rw [h0, h1, h3]
  simp only [norm_zero, zero_mul, zero_add]
  have h2 := norm_balBeta_two_le
  have h4 := norm_balBeta_four_le
  have hsum : ‖balBeta 2‖ * (((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2 +
      ‖balBeta 4‖ * (((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4 ≤ 159 / 320 := by
    have ht2 : ‖balBeta 2‖ * (((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2 ≤ 39 / 80 := by
      have h := mul_le_mul_of_nonneg_left h2
        (by norm_num : (0 : ℝ) ≤ (((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2)
      have heq : ((((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2) * ‖balBeta 2‖ =
          ‖balBeta 2‖ * (((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2 := by ring
      rw [heq] at h
      calc
        ‖balBeta 2‖ * (((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2 ≤
            ((((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2) * (13 / 20) := h
        _ = 39 / 80 := by norm_num
    have ht4 : ‖balBeta 4‖ * (((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4 ≤ 3 / 320 := by
      have h := mul_le_mul_of_nonneg_left h4
        (by norm_num : (0 : ℝ) ≤ (((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4)
      have heq : ((((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4) * ‖balBeta 4‖ =
          ‖balBeta 4‖ * (((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4 := by ring
      rw [heq] at h
      calc
        ‖balBeta 4‖ * (((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4 ≤
            ((((4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 4) * (3 / 100) := h
        _ = 3 / 320 := by norm_num
    linarith
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  convert hsum using 1; ring

lemma balN_eval (u : Wq 2 exD) (x y : ℝ) :
    eval (balN u) x y = balNpt x y (eval u x y) := by
  unfold balN balNpt
  rw [eval_polyReaction, sum_range_five]
  by_cases hx : x ∈ exD.closed
  · have hxI : x ∈ Set.Icc exD.a exD.b := hx
    have e0 : eval (balBeta 0) x y = 0 := by
      simp [balBeta, eval_zero]
    have e1 : eval (balBeta 1) x y = 0 := by
      simp [balBeta, eval_zero]
    have e3 : eval (balBeta 3) x y = 0 := by
      simp [balBeta, eval_zero]
    have e2 : eval (balBeta 2) x y = 7 / 20 + 3 / 10 * (x - 1) := by
      simp only [balBeta]
      norm_num
      rw [eval_singleC 0 b3CM hxI y, b3CM_apply]
      norm_num
    have e4 : eval (balBeta 4) x y = 3 / 100 := by
      simp only [balBeta]
      norm_num
      rw [eval_singleC 0 (constCM (3 / 100)) hxI y, constCM_apply]
      norm_num
    rw [e0, e1, e2, e3, e4]
    ring_nf
  · have hxI : x ∉ Set.Icc exD.a exD.b := hx
    have e0 : eval (balBeta 0) x y = 0 := by simp [balBeta, eval_zero]
    have e1 : eval (balBeta 1) x y = 0 := by simp [balBeta, eval_zero]
    have e2 : eval (balBeta 2) x y = 0 := by
      simp only [balBeta]
      norm_num
      exact eval_singleC_out 0 b3CM hxI y
    have e3 : eval (balBeta 3) x y = 0 := by simp [balBeta, eval_zero]
    have e4 : eval (balBeta 4) x y = 0 := by
      simp only [balBeta]
      norm_num
      exact eval_singleC_out 0 (constCM (3 / 100)) hxI y
    have huout : eval u x y = 0 := by unfold eval; rw [dite_eq_right hxI]
    rw [e0, e1, e2, e3, e4]
    simp only [zero_mul, add_zero]
    rw [huout]
    norm_num [balNpt]

def balG (y : ℝ) : ℝ := (1 / 32) * Real.cos y
def balG1 (y : ℝ) : ℝ := (-(1 / 32)) * Real.sin y
def balG2 (y : ℝ) : ℝ := (-(1 / 32)) * Real.cos y
def balH (y : ℝ) : ℝ := (1 / 32) * Real.sin y
def balH1 (y : ℝ) : ℝ := (1 / 32) * Real.cos y
def balH2 (y : ℝ) : ℝ := (-(1 / 32)) * Real.sin y

lemma balG_deriv (y : ℝ) : HasDerivAt balG (balG1 y) y := by
  have h := (Real.hasDerivAt_cos y).const_mul (1 / 32)
  have h' : HasDerivAt (fun z => (1 / 32) * Real.cos z) ((1 / 32) * -Real.sin y) y := h
  have hder : (1 / 32) * -Real.sin y = balG1 y := by unfold balG1; ring
  exact h'.congr_deriv hder

lemma balG1_deriv (y : ℝ) : HasDerivAt balG1 (balG2 y) y := by
  have h := (Real.hasDerivAt_sin y).const_mul (-(1 / 32))
  have h' : HasDerivAt (fun z => (-(1 / 32)) * Real.sin z) ((-(1 / 32)) * Real.cos y) y := h
  exact h'.congr_deriv rfl

lemma balH_deriv (y : ℝ) : HasDerivAt balH (balH1 y) y := by
  have h := (Real.hasDerivAt_sin y).const_mul (1 / 32)
  have h' : HasDerivAt (fun z => (1 / 32) * Real.sin z) ((1 / 32) * Real.cos y) y := h
  exact h'

lemma balH1_deriv (y : ℝ) : HasDerivAt balH1 (balH2 y) y := by
  have h := (Real.hasDerivAt_cos y).const_mul (1 / 32)
  have h' : HasDerivAt (fun z => (1 / 32) * Real.cos z) ((1 / 32) * -Real.sin y) y := h
  have hder : (1 / 32) * -Real.sin y = balH2 y := by unfold balH2; ring
  exact h'.congr_deriv hder

lemma balG_periodic : Periodic balG (2 * Real.pi) := by
  intro y
  have h := Real.cos_periodic y
  have := congrArg (fun t : ℝ => (1 / 32) * t) h
  simpa only [balG] using this

lemma balH_periodic : Periodic balH (2 * Real.pi) := by
  intro y
  have h := Real.sin_periodic y
  have := congrArg (fun t : ℝ => (1 / 32) * t) h
  simpa only [balH] using this

lemma balG_abs_le (y : ℝ) : |balG y| ≤ 1 / 32 := by
  have hcos : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
  unfold balG
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  nlinarith [abs_nonneg (Real.cos y), hcos]

lemma balG1_abs_le (y : ℝ) : |balG1 y| ≤ 1 / 32 := by
  have hsin : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
  unfold balG1
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  nlinarith [abs_nonneg (Real.sin y), hsin]

lemma balG2_abs_le (y : ℝ) : |balG2 y| ≤ 1 / 32 := by
  have hcos : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
  unfold balG2
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  nlinarith [abs_nonneg (Real.cos y), hcos]

lemma balH_abs_le (y : ℝ) : |balH y| ≤ 1 / 32 := by
  have h := Real.abs_sin_le_one y
  unfold balH
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  nlinarith [abs_nonneg (Real.sin y), h]

lemma balH1_abs_le (y : ℝ) : |balH1 y| ≤ 1 / 32 := by
  have h := Real.abs_cos_le_one y
  unfold balH1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  nlinarith [abs_nonneg (Real.cos y), h]

lemma balH2_abs_le (y : ℝ) : |balH2 y| ≤ 1 / 32 := by
  have h := Real.abs_sin_le_one y
  unfold balH2
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  nlinarith [abs_nonneg (Real.sin y), h]

def balPIL (ξ y : ℝ) : ℝ := prof (1 / 2) (1 / 10) (balG y) ξ
def balPILx (ξ y : ℝ) : ℝ :=
  -(1 / 2) * balPIL ξ y - (1 / 10) * (balPIL ξ y) ^ 3
def balPILxx (ξ y : ℝ) : ℝ :=
  -(1 / 2) * balPILx ξ y - (3 / 10) * (balPIL ξ y) ^ 2 * balPILx ξ y
def balPILy (ξ y : ℝ) : ℝ :=
  profA1 (1 / 2) (1 / 10) (balG y) ξ * balG1 y
def balPILyy (ξ y : ℝ) : ℝ :=
  profA2 (1 / 2) (1 / 10) (balG y) ξ * balG1 y ^ 2 +
    profA1 (1 / 2) (1 / 10) (balG y) ξ * balG2 y

def balPIR (η y : ℝ) : ℝ := prof 2 (1 / 10) (balH y) η
def balPIRx (η y : ℝ) : ℝ :=
  -2 * balPIR η y - (1 / 10) * (balPIR η y) ^ 3
def balPIRxx (η y : ℝ) : ℝ :=
  -2 * balPIRx η y - (3 / 10) * (balPIR η y) ^ 2 * balPIRx η y
def balPIRy (η y : ℝ) : ℝ :=
  profA1 2 (1 / 10) (balH y) η * balH1 y
def balPIRyy (η y : ℝ) : ℝ :=
  profA2 2 (1 / 10) (balH y) η * balH1 y ^ 2 +
    profA1 2 (1 / 10) (balH y) η * balH2 y

lemma balPIL_dx (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun z => balPIL z y) (balPILx ξ y) ξ := by
  have h := prof_deriv_xi (lam := 1 / 2) (mu := 1 / 10) (A := balG y)
    (xi := ξ) (by norm_num) (by norm_num) hξ
  have hfun : (fun z => balPIL z y) =
      (fun z => prof (1 / 2) (1 / 10) (balG y) z) := rfl
  rw [hfun]
  have hder : -(1 / 2) * prof (1 / 2) (1 / 10) (balG y) ξ -
      (1 / 10) * (prof (1 / 2) (1 / 10) (balG y) ξ) ^ 3 = balPILx ξ y := by
    unfold balPILx balPIL; ring
  exact h.congr_deriv hder

lemma balPIL_dxx (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun z => balPILx z y) (balPILxx ξ y) ξ := by
  have hP := balPIL_dx ξ y hξ
  have h1 := hP.const_mul (-(1 / 2))
  have h3 := (hP.pow 3).const_mul (1 / 10)
  have h := h1.sub h3
  refine h.congr_deriv ?_
  unfold balPILxx
  ring

lemma balPIL_dy (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (balPIL ξ) (balPILy ξ y) y := by
  have hA := prof_deriv_A (lam := 1 / 2) (mu := 1 / 10)
    (A := balG y) (xi := ξ) (by norm_num) (by norm_num) hξ
  have h := hA.comp y (balG_deriv y)
  exact h

lemma balPIL_dyy (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (balPILy ξ) (balPILyy ξ y) y := by
  have hA2 := prof_deriv_A2 (lam := 1 / 2) (mu := 1 / 10)
    (A := balG y) (xi := ξ) (by norm_num) (by norm_num) hξ
  have h := (hA2.comp y (balG_deriv y)).mul (balG1_deriv y)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  unfold balPILyy
  ring

lemma balPIR_dx (η y : ℝ) (hη : 0 ≤ η) :
    HasDerivAt (fun z => balPIR z y) (balPIRx η y) η := by
  have h := prof_deriv_xi (lam := 2) (mu := 1 / 10) (A := balH y)
    (xi := η) (by norm_num) (by norm_num) hη
  have hfun : (fun z => balPIR z y) =
      (fun z => prof 2 (1 / 10) (balH y) z) := rfl
  rw [hfun]
  have hder : -2 * prof 2 (1 / 10) (balH y) η -
      (1 / 10) * (prof 2 (1 / 10) (balH y) η) ^ 3 = balPIRx η y := by
    unfold balPIRx balPIR; ring
  exact h.congr_deriv hder

lemma balPIR_dxx (η y : ℝ) (hη : 0 ≤ η) :
    HasDerivAt (fun z => balPIRx z y) (balPIRxx η y) η := by
  have hP := balPIR_dx η y hη
  have h1 := hP.const_mul (-2)
  have h3 := (hP.pow 3).const_mul (1 / 10)
  have h := h1.sub h3
  refine h.congr_deriv ?_
  unfold balPIRxx
  ring

lemma balPIR_dy (η y : ℝ) (hη : 0 ≤ η) :
    HasDerivAt (balPIR η) (balPIRy η y) y := by
  have hA := prof_deriv_A (lam := 2) (mu := 1 / 10)
    (A := balH y) (xi := η) (by norm_num) (by norm_num) hη
  have h := hA.comp y (balH_deriv y)
  exact h

lemma balPIR_dyy (η y : ℝ) (hη : 0 ≤ η) :
    HasDerivAt (balPIRy η) (balPIRyy η y) y := by
  have hA2 := prof_deriv_A2 (lam := 2) (mu := 1 / 10)
    (A := balH y) (xi := η) (by norm_num) (by norm_num) hη
  have h := (hA2.comp y (balH_deriv y)).mul (balH1_deriv y)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  unfold balPIRyy
  ring

lemma prof_zero (lam mu A : ℝ) : prof lam mu A 0 = A := by
  unfold prof
  norm_num

lemma prof_continuousOn {A : ℝ → ℝ} (hA : Continuous A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    ContinuousOn (fun p : ℝ × ℝ => prof lam mu (A p.2) p.1)
      (Set.Ici 0 ×ˢ univ) := by
  have hnum : Continuous (fun p : ℝ × ℝ => A p.2 * Real.exp (-lam * p.1)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => A p.2) := hA.comp continuous_snd
    have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-lam * p.1)) := by
      have hlin : Continuous (fun p : ℝ × ℝ => -lam * p.1) := by fun_prop
      exact Real.continuous_exp.comp hlin
    exact h1.mul h2
  have hQcont : Continuous (fun p : ℝ × ℝ => profQ lam mu (A p.2) p.1) := by
    unfold profQ
    have hA2 : Continuous (fun p : ℝ × ℝ => (A p.2) ^ 2) :=
      (hA.comp continuous_snd).pow 2
    have hexp : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * lam * p.1)) := by
      have hlin : Continuous (fun p : ℝ × ℝ => -2 * lam * p.1) := by fun_prop
      exact Real.continuous_exp.comp hlin
    have hterm : Continuous (fun p : ℝ × ℝ =>
        (mu / lam) * (A p.2) ^ 2 * (1 - Real.exp (-2 * lam * p.1))) :=
      (continuous_const.mul hA2).mul (continuous_const.sub hexp)
    exact continuous_const.add hterm
  have hden : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (profQ lam mu (A p.2) p.1)) :=
    Real.continuous_sqrt.comp hQcont
  have hne : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
      Real.sqrt (profQ lam mu (A p.2) p.1) ≠ 0 := by
    intro p hp
    exact Real.sqrt_ne_zero'.mpr (prof_Q_pos hlam hmu hp.1)
  have hdiv := hnum.continuousOn.div hden.continuousOn hne
  have hfun : ((fun p : ℝ × ℝ => A p.2 * Real.exp (-lam * p.1)) /
      (fun p : ℝ × ℝ => Real.sqrt (profQ lam mu (A p.2) p.1))) =
      (fun p : ℝ × ℝ => prof lam mu (A p.2) p.1) := by
    funext p
    unfold prof
    rfl
  rw [hfun] at hdiv
  exact hdiv

lemma profQ_ge_one {lam mu A ξ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hξ : 0 ≤ ξ) :
    1 ≤ profQ lam mu A ξ := by
  unfold profQ
  have hexp_le : Real.exp (-2 * lam * ξ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hlam.le hξ]
  have hterm : 0 ≤ (mu / lam) * A ^ 2 * (1 - Real.exp (-2 * lam * ξ)) :=
    mul_nonneg (mul_nonneg (div_nonneg hmu.le hlam.le) (sq_nonneg A))
      (sub_nonneg.mpr hexp_le)
  linarith

lemma profQ_sqrt_ge_one {lam mu A ξ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hξ : 0 ≤ ξ) :
    1 ≤ Real.sqrt (profQ lam mu A ξ) := by
  have h := Real.sqrt_le_sqrt (profQ_ge_one (A := A) hlam hmu hξ)
  simpa using h

lemma prof_abs_le_exp {lam mu A ξ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hξ : 0 ≤ ξ) :
    |prof lam mu A ξ| ≤ |A| * Real.exp (-lam * ξ) := by
  have hsqrt1 := profQ_sqrt_ge_one (A := A) hlam hmu hξ
  have hsqrtpos : 0 < Real.sqrt (profQ lam mu A ξ) := by linarith
  rw [prof_eq, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hsqrtpos]
  have hinv : 1 / Real.sqrt (profQ lam mu A ξ) ≤ 1 := by
    rw [div_le_one hsqrtpos]
    exact hsqrt1
  calc
    |A| * Real.exp (-lam * ξ) / Real.sqrt (profQ lam mu A ξ)
        = (|A| * Real.exp (-lam * ξ)) *
          (1 / Real.sqrt (profQ lam mu A ξ)) := by ring
    _ ≤ (|A| * Real.exp (-lam * ξ)) * 1 :=
      mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (abs_nonneg A) (Real.exp_pos _).le)
    _ = |A| * Real.exp (-lam * ξ) := by ring

lemma profA1_abs_le_exp {lam mu A ξ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hξ : 0 ≤ ξ) :
    |profA1 lam mu A ξ| ≤ Real.exp (-lam * ξ) := by
  have hsqrt1 := profQ_sqrt_ge_one (A := A) hlam hmu hξ
  have hsqrtpos : 0 < Real.sqrt (profQ lam mu A ξ) := by linarith
  have hcube1 : 1 ≤ Real.sqrt (profQ lam mu A ξ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hsqrt1 3
    simpa using h
  have hcube_pos : 0 < Real.sqrt (profQ lam mu A ξ) ^ 3 := by linarith
  unfold profA1
  rw [abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hcube_pos]
  have hinv : 1 / Real.sqrt (profQ lam mu A ξ) ^ 3 ≤ 1 := by
    rw [div_le_one hcube_pos]
    exact hcube1
  calc
    Real.exp (-lam * ξ) / Real.sqrt (profQ lam mu A ξ) ^ 3
        = Real.exp (-lam * ξ) * (1 / Real.sqrt (profQ lam mu A ξ) ^ 3) := by ring
    _ ≤ Real.exp (-lam * ξ) * 1 :=
      mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    _ = Real.exp (-lam * ξ) := by ring

lemma profA2_abs_le_exp {lam mu A ξ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hξ : 0 ≤ ξ)
    (hcoef : 3 * (mu / lam) * |A| ≤ 1) :
    |profA2 lam mu A ξ| ≤ Real.exp (-lam * ξ) := by
  have hsqrt1 := profQ_sqrt_ge_one (A := A) hlam hmu hξ
  have hexp_le : Real.exp (-2 * lam * ξ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hlam.le hξ]
  have hpow5 : 1 ≤ Real.sqrt (profQ lam mu A ξ) ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hsqrt1 5
    simpa using h
  have hpow5_pos : 0 < Real.sqrt (profQ lam mu A ξ) ^ 5 := by linarith
  have h1exp : |1 - Real.exp (-2 * lam * ξ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    have hnonneg : 0 ≤ Real.exp (-2 * lam * ξ) := (Real.exp_pos _).le
    linarith
  have hnum : |3 * (mu / lam) * (1 - Real.exp (-2 * lam * ξ)) * A| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (div_pos hmu hlam)]
    have h3 : 0 ≤ 3 := by norm_num
    have hmu' : 0 ≤ mu / lam := (div_pos hmu hlam).le
    have hfac : |1 - Real.exp (-2 * lam * ξ)| ≤ 1 := h1exp
    have hA' : 0 ≤ |A| := abs_nonneg A
    have hprod : 3 * (mu / lam) * |1 - Real.exp (-2 * lam * ξ)| * |A| ≤
        3 * (mu / lam) * 1 * |A| := by
      gcongr
    have hcoef' : 3 * (mu / lam) * 1 * |A| ≤ 1 := by simpa using hcoef
    exact le_trans hprod hcoef'
  unfold profA2
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdiv : |-(3 * (mu / lam) * (1 - Real.exp (-2 * lam * ξ)) * A) /
      Real.sqrt (profQ lam mu A ξ) ^ 5| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hpow5_pos]
    exact le_trans (div_le_self (abs_nonneg _) hpow5) hnum
  calc
    Real.exp (-lam * ξ) *
        |-(3 * (mu / lam) * (1 - Real.exp (-2 * lam * ξ)) * A) /
          Real.sqrt (profQ lam mu A ξ) ^ 5|
        ≤ Real.exp (-lam * ξ) * 1 :=
      mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
    _ = Real.exp (-lam * ξ) := by ring

lemma balG_cont : Continuous balG :=
  continuous_iff_continuousAt.mpr fun y => (balG_deriv y).continuousAt

lemma balH_cont : Continuous balH :=
  continuous_iff_continuousAt.mpr fun y => (balH_deriv y).continuousAt

lemma balPIL_cont :
    ContinuousOn (fun p : ℝ × ℝ => balPIL p.1 p.2)
      (Set.Ici 0 ×ˢ univ) := by
  simpa only [balPIL] using
    prof_continuousOn (A := balG) balG_cont (lam := 1 / 2) (mu := 1 / 10)
      (by norm_num) (by norm_num)

lemma balPIR_cont :
    ContinuousOn (fun p : ℝ × ℝ => balPIR p.1 p.2)
      (Set.Ici 0 ×ˢ univ) := by
  simpa only [balPIR] using
    prof_continuousOn (A := balH) balH_cont (lam := 2) (mu := 1 / 10)
      (by norm_num) (by norm_num)

lemma balPIL_periodic (ξ : ℝ) : Periodic (balPIL ξ) (2 * Real.pi) := by
  intro y
  have h := congrArg (fun a : ℝ => prof (1 / 2) (1 / 10) a ξ) (balG_periodic y)
  simpa only [balPIL] using h

lemma balPIR_periodic (η : ℝ) : Periodic (balPIR η) (2 * Real.pi) := by
  intro y
  have h := congrArg (fun a : ℝ => prof 2 (1 / 10) a η) (balH_periodic y)
  simpa only [balPIR] using h

lemma balPIL_zero (y : ℝ) :
    balPIL 0 y = bdyLeftFun balancedBoundary y - balU0Fun exD.a y := by
  rw [balPIL, prof_zero, bdyLeft_balanced]
  have ha : exD.a = 1 := rfl
  rw [ha]
  unfold balG balU0Fun balF
  norm_num

lemma balPIR_zero (y : ℝ) :
    balPIR 0 y = bdyRightFun balancedBoundary y - balU0Fun exD.b y := by
  rw [balPIR, prof_zero, bdyRight_balanced]
  have hb : exD.b = 2 := rfl
  rw [hb]
  unfold balH balU0Fun balF
  norm_num

lemma poly_bal_deriv (a b x : ℝ) :
    HasDerivAt (fun z : ℝ => z + a * z ^ 3 + b * z ^ 5)
      (1 + a * (3 * x ^ 2) + b * (5 * x ^ 4)) x := by
  have h1 : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id' x
  have h3raw : HasDerivAt (fun z : ℝ => z ^ 3) ((3 : ℕ) * x ^ (3 - 1)) x :=
    hasDerivAt_pow 3 x
  have h3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * x ^ 2) x := by
    convert h3raw using 1
  have h5raw : HasDerivAt (fun z : ℝ => z ^ 5) ((5 : ℕ) * x ^ (5 - 1)) x :=
    hasDerivAt_pow 5 x
  have h5 : HasDerivAt (fun z : ℝ => z ^ 5) (5 * x ^ 4) x := by
    convert h5raw using 1
  have h := (h1.add (h3.const_mul a)).add (h5.const_mul b)
  exact h

lemma strictMono_bal_poly (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    StrictMono (fun z : ℝ => z + a * z ^ 3 + b * z ^ 5) := by
  apply strictMono_of_deriv_pos
  intro x
  have hder := poly_bal_deriv a b x
  have hderiv : deriv (fun z : ℝ => z + a * z ^ 3 + b * z ^ 5) x =
      1 + a * (3 * x ^ 2) + b * (5 * x ^ 4) := hder.deriv
  rw [hderiv]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hA : 0 ≤ a * (3 * x ^ 2) :=
    mul_nonneg ha (mul_nonneg (by norm_num) hx2)
  have hB : 0 ≤ b * (5 * x ^ 4) :=
    mul_nonneg hb (mul_nonneg (by norm_num) hx4)
  linarith

lemma norm_balFdata_le : ‖balFdata‖ ≤ 423 / 3200 := by
  unfold balFdata
  have hN := balN_bound_field balU0Wq (by linarith [norm_balU0Wq_le])
  calc
    ‖balU0Wq + balN balU0Wq‖ ≤ ‖balU0Wq‖ + ‖balN balU0Wq‖ :=
      norm_add_le _ _
    _ ≤ 1 / 20 + 263 / 3200 := add_le_add norm_balU0Wq_le hN
    _ = 423 / 3200 := by norm_num

def balancedSD : AnnulusSemilinearData exAnnulus 2 where
  c := 1
  c0 := 1
  hc := by norm_num
  hc0 := by norm_num
  drift := fun _ => 3 / 2
  hdrift := by
    have h : ContDiff ℝ 1 (fun _ : ℝ => (3 / 2 : ℝ)) := contDiff_const
    exact h.contDiffOn
  F := balFdata
  B := balancedBoundary
  N := balN
  N_pt := balNpt
  hN_eval := balN_eval
  R := 1 / 2
  M := 263 / 3200
  L := 159 / 320
  hR := by norm_num
  hM := by norm_num
  hL := by norm_num
  hN_bound := balN_bound_field
  hN_lip := balN_lip_field
  hLinBase := by
    rw [bdyNorm_balanced]
    have hF := norm_balFdata_le
    norm_num at hF ⊢
    linarith
  hLc := by norm_num
  hmono := by
    intro x hx y z w hzw
    have hxI : x ∈ Set.Icc exD.a exD.b := Set.Ioo_subset_Icc_self hx
    have hx0 : 1 ≤ x := hxI.1
    have hx1 : x ≤ 2 := hxI.2
    have ha : 0 ≤ 7 / 20 + 3 / 10 * (x - 1) := by linarith
    have hb : 0 ≤ (3 / 100 : ℝ) := by norm_num
    have hstrict := strictMono_bal_poly (7 / 20 + 3 / 10 * (x - 1)) (3 / 100) ha hb hzw
    have hz : (1 : ℝ) * z + ((7 / 20 + 3 / 10 * (x - 1)) * z ^ 3 + (3 / 100) * z ^ 5) =
        z + (7 / 20 + 3 / 10 * (x - 1)) * z ^ 3 + (3 / 100) * z ^ 5 := by ring
    have hw : (1 : ℝ) * w + ((7 / 20 + 3 / 10 * (x - 1)) * w ^ 3 + (3 / 100) * w ^ 5) =
        w + (7 / 20 + 3 / 10 * (x - 1)) * w ^ 3 + (3 / 100) * w ^ 5 := by ring
    unfold balNpt
    rw [hz, hw]
    exact hstrict
  hBlower := by
    intro x hx y z w hwz
    have hxI : x ∈ Set.Icc exD.a exD.b := Set.Ioo_subset_Icc_self hx
    have hx0 : 1 ≤ x := hxI.1
    have ha : 0 ≤ 7 / 20 + 3 / 10 * (x - 1) := by linarith
    have hb : 0 ≤ (3 / 100 : ℝ) := by norm_num
    have h3le : w ^ 3 ≤ z ^ 3 :=
      (show Odd 3 by norm_num).strictMono_pow.monotone hwz
    have h5le : w ^ 5 ≤ z ^ 5 :=
      (show Odd 5 by norm_num).strictMono_pow.monotone hwz
    have hA : 0 ≤ (7 / 20 + 3 / 10 * (x - 1)) * (z ^ 3 - w ^ 3) :=
      mul_nonneg ha (sub_nonneg.mpr h3le)
    have hB : 0 ≤ (3 / 100) * (z ^ 5 - w ^ 5) :=
      mul_nonneg hb (sub_nonneg.mpr h5le)
    change (1 : ℝ) * (z - w) ≤
      (1 * z + ((7 / 20 + 3 / 10 * (x - 1)) * z ^ 3 + (3 / 100) * z ^ 5)) -
        (1 * w + ((7 / 20 + 3 / 10 * (x - 1)) * w ^ 3 + (3 / 100) * w ^ 5))
    nlinarith [hwz, hA, hB]

lemma balG_abs_le_one (y : ℝ) : |balG y| ≤ 1 := by
  have := balG_abs_le y
  linarith

lemma balH_abs_le_one (y : ℝ) : |balH y| ≤ 1 := by
  have := balH_abs_le y
  linarith

lemma balPIL_ode (ξ y : ℝ) (_hξ : 0 ≤ ξ) :
    -balPILxx ξ y + balancedSD.drift exD.a * balPILx ξ y +
      totalB balancedSD exD.a y (balU0Fun exD.a y + balPIL ξ y) -
      totalB balancedSD exD.a y (balU0Fun exD.a y) = 0 := by
  have ha : exD.a = 1 := rfl
  rw [ha]
  dsimp only [totalB, balancedSD]
  norm_num
  unfold balNpt balU0Fun balF balPILxx
  unfold balPILx
  unfold balPIL
  norm_num
  ring_nf

lemma balPIR_ode (η y : ℝ) (_hη : 0 ≤ η) :
    -balPIRxx η y - balancedSD.drift exD.b * balPIRx η y +
      totalB balancedSD exD.b y (balU0Fun exD.b y + balPIR η y) -
      totalB balancedSD exD.b y (balU0Fun exD.b y) = 0 := by
  have hb : exD.b = 2 := rfl
  rw [hb]
  dsimp only [totalB, balancedSD]
  norm_num
  unfold balNpt balU0Fun balF balPIRxx
  unfold balPIRx
  unfold balPIR
  norm_num
  ring_nf

lemma abs_cube_le_self {x : ℝ} (hx : |x| ≤ 1) : |x ^ 3| ≤ |x| := by
  rw [abs_pow]
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : |x| ^ 2 ≤ 1 := by
    calc
      |x| ^ 2 = |x| * |x| := by ring
      _ ≤ 1 * 1 := mul_le_mul hx hx h0 (by norm_num)
      _ = 1 := by norm_num
  calc
    |x| ^ 3 = |x| * |x| ^ 2 := by ring
    _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left h2 h0
    _ = |x| := by ring

lemma abs_sqr_le_sq {x : ℝ} {c : ℝ} (hx : |x| ≤ c) (hc : 0 ≤ c) :
    |x ^ 2| ≤ c ^ 2 := by
  rw [abs_pow]
  have h0 : 0 ≤ |x| := abs_nonneg x
  calc
    |x| ^ 2 = |x| * |x| := by ring
    _ ≤ c * c := mul_le_mul hx hx h0 hc
    _ = c ^ 2 := by ring

lemma balPIL_decay_bound (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    |balPIL ξ y| ≤ 1 * Real.exp (-(1 / 2) * ξ) := by
  have h := prof_abs_le_exp (lam := 1 / 2) (mu := 1 / 10)
    (A := balG y) (ξ := ξ) (by norm_num) (by norm_num) hξ
  have hG := balG_abs_le y
  have hexp : 0 ≤ Real.exp (-(1 / 2) * ξ) := (Real.exp_pos _).le
  calc
    |balPIL ξ y| ≤ |balG y| * Real.exp (-(1 / 2) * ξ) := h
    _ ≤ (1 / 32) * Real.exp (-(1 / 2) * ξ) :=
      mul_le_mul_of_nonneg_right hG hexp
    _ ≤ 1 * Real.exp (-(1 / 2) * ξ) := by
      apply mul_le_mul_of_nonneg_right _ hexp
      norm_num

lemma balPIR_decay_bound (η y : ℝ) (hη : 0 ≤ η) :
    |balPIR η y| ≤ 1 * Real.exp (-2 * η) := by
  have h := prof_abs_le_exp (lam := 2) (mu := 1 / 10)
    (A := balH y) (ξ := η) (by norm_num) (by norm_num) hη
  have hH := balH_abs_le y
  have hexp : 0 ≤ Real.exp (-2 * η) := (Real.exp_pos _).le
  calc
    |balPIR η y| ≤ |balH y| * Real.exp (-2 * η) := h
    _ ≤ (1 / 32) * Real.exp (-2 * η) :=
      mul_le_mul_of_nonneg_right hH hexp
    _ ≤ 1 * Real.exp (-2 * η) := by
      apply mul_le_mul_of_nonneg_right _ hexp
      norm_num

lemma balPILx_decay_bound (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    |balPILx ξ y| ≤ 1 * Real.exp (-(1 / 2) * ξ) := by
  have hP := balPIL_decay_bound ξ y hξ
  have hexp_le : Real.exp (-(1 / 2) * ξ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hP1 : |balPIL ξ y| ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hexp_le (by norm_num : (0 : ℝ) ≤ 1)
    exact hP.trans (by simpa using this)
  have hP3 : |(balPIL ξ y) ^ 3| ≤ |balPIL ξ y| := abs_cube_le_self hP1
  have htri : |-(1 / 2) * balPIL ξ y - (1 / 10) * (balPIL ξ y) ^ 3| ≤
      |-(1 / 2) * balPIL ξ y| + |(1 / 10) * (balPIL ξ y) ^ 3| := by
    calc
      |-(1 / 2) * balPIL ξ y - (1 / 10) * (balPIL ξ y) ^ 3|
          = |(-(1 / 2) * balPIL ξ y) + (-((1 / 10) * (balPIL ξ y) ^ 3))| := by
        congr 1
      _ ≤ |-(1 / 2) * balPIL ξ y| + |-((1 / 10) * (balPIL ξ y) ^ 3)| :=
        abs_add_le _ _
      _ = |-(1 / 2) * balPIL ξ y| + |(1 / 10) * (balPIL ξ y) ^ 3| := by
        rw [abs_neg]
  have h1 : |-(1 / 2) * balPIL ξ y| ≤ (1 / 2) * Real.exp (-(1 / 2) * ξ) := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [one_mul, mul_one] using this
  have h2 : |(1 / 10) * (balPIL ξ y) ^ 3| ≤ (1 / 10) * Real.exp (-(1 / 2) * ξ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    calc
      (1 / 10) * |(balPIL ξ y) ^ 3| ≤ (1 / 10) * |balPIL ξ y| :=
        mul_le_mul_of_nonneg_left hP3 (by norm_num)
      _ ≤ (1 / 10) * (1 * Real.exp (-(1 / 2) * ξ)) :=
        mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = (1 / 10) * Real.exp (-(1 / 2) * ξ) := by ring
  calc
    |balPILx ξ y| ≤ |-(1 / 2) * balPIL ξ y| + |(1 / 10) * (balPIL ξ y) ^ 3| := by
      simpa only [balPILx, sub_eq_add_neg] using htri
    _ ≤ (1 / 2) * Real.exp (-(1 / 2) * ξ) + (1 / 10) * Real.exp (-(1 / 2) * ξ) :=
      add_le_add h1 h2
    _ ≤ 1 * Real.exp (-(1 / 2) * ξ) := by
      have hexp : 0 ≤ Real.exp (-(1 / 2) * ξ) := (Real.exp_pos _).le
      nlinarith

lemma balPIRx_decay_bound (η y : ℝ) (hη : 0 ≤ η) :
    |balPIRx η y| ≤ 3 * Real.exp (-2 * η) := by
  have hP := balPIR_decay_bound η y hη
  have hexp_le : Real.exp (-2 * η) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hP1 : |balPIR η y| ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hexp_le (by norm_num : (0 : ℝ) ≤ 1)
    exact hP.trans (by simpa using this)
  have hP3 : |(balPIR η y) ^ 3| ≤ |balPIR η y| := abs_cube_le_self hP1
  have htri : |(-2) * balPIR η y - (1 / 10) * (balPIR η y) ^ 3| ≤
      |(-2) * balPIR η y| + |(1 / 10) * (balPIR η y) ^ 3| := by
    calc
      |(-2) * balPIR η y - (1 / 10) * (balPIR η y) ^ 3|
          = |((-2) * balPIR η y) + (-((1 / 10) * (balPIR η y) ^ 3))| := by
        congr 1
      _ ≤ |(-2) * balPIR η y| + |-((1 / 10) * (balPIR η y) ^ 3)| :=
        abs_add_le _ _
      _ = |(-2) * balPIR η y| + |(1 / 10) * (balPIR η y) ^ 3| := by
        rw [abs_neg]
  have h1 : |(-2) * balPIR η y| ≤ 2 * Real.exp (-2 * η) := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [one_mul, mul_one] using this
  have h2 : |(1 / 10) * (balPIR η y) ^ 3| ≤ (1 / 10) * Real.exp (-2 * η) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    calc
      (1 / 10) * |(balPIR η y) ^ 3| ≤ (1 / 10) * |balPIR η y| :=
        mul_le_mul_of_nonneg_left hP3 (by norm_num)
      _ ≤ (1 / 10) * (1 * Real.exp (-2 * η)) :=
        mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = (1 / 10) * Real.exp (-2 * η) := by ring
  calc
    |balPIRx η y| ≤ |(-2) * balPIR η y| + |(1 / 10) * (balPIR η y) ^ 3| := by
      simpa only [balPIRx, sub_eq_add_neg] using htri
    _ ≤ 2 * Real.exp (-2 * η) + (1 / 10) * Real.exp (-2 * η) :=
      add_le_add h1 h2
    _ ≤ 3 * Real.exp (-2 * η) := by
      have hexp : 0 ≤ Real.exp (-2 * η) := (Real.exp_pos _).le
      nlinarith

lemma balPILyy_decay_bound (ξ y : ℝ) (hξ : 0 ≤ ξ) :
    |balPILyy ξ y| ≤ 1 * Real.exp (-(1 / 2) * ξ) := by
  have hA2 := profA2_abs_le_exp (lam := 1 / 2) (mu := 1 / 10)
    (A := balG y) (ξ := ξ) (by norm_num) (by norm_num) hξ (by
      have hG := balG_abs_le y
      nlinarith)
  have hA1 := profA1_abs_le_exp (lam := 1 / 2) (mu := 1 / 10)
    (A := balG y) (ξ := ξ) (by norm_num) (by norm_num) hξ
  have hG1 := balG1_abs_le y
  have hG2 := balG2_abs_le y
  have hsq := abs_sqr_le_sq hG1 (by norm_num : (0 : ℝ) ≤ 1 / 32)
  have hexp : 0 ≤ Real.exp (-(1 / 2) * ξ) := (Real.exp_pos _).le
  have htri : |profA2 (1 / 2) (1 / 10) (balG y) ξ * balG1 y ^ 2 +
      profA1 (1 / 2) (1 / 10) (balG y) ξ * balG2 y| ≤
      |profA2 (1 / 2) (1 / 10) (balG y) ξ * balG1 y ^ 2| +
        |profA1 (1 / 2) (1 / 10) (balG y) ξ * balG2 y| := abs_add_le _ _
  have ht1 : |profA2 (1 / 2) (1 / 10) (balG y) ξ * balG1 y ^ 2| ≤
      Real.exp (-(1 / 2) * ξ) * (1 / 32) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul hA2 hsq (abs_nonneg _) hexp
  have ht2 : |profA1 (1 / 2) (1 / 10) (balG y) ξ * balG2 y| ≤
      Real.exp (-(1 / 2) * ξ) * (1 / 32) := by
    rw [abs_mul]
    exact mul_le_mul hA1 hG2 (abs_nonneg _) hexp
  calc
    |balPILyy ξ y| ≤ |profA2 (1 / 2) (1 / 10) (balG y) ξ * balG1 y ^ 2| +
        |profA1 (1 / 2) (1 / 10) (balG y) ξ * balG2 y| := by
      simpa only [balPILyy] using htri
    _ ≤ Real.exp (-(1 / 2) * ξ) * (1 / 32) ^ 2 +
        Real.exp (-(1 / 2) * ξ) * (1 / 32) := add_le_add ht1 ht2
    _ ≤ 1 * Real.exp (-(1 / 2) * ξ) := by
      nlinarith [hexp]

lemma balPIRyy_decay_bound (η y : ℝ) (hη : 0 ≤ η) :
    |balPIRyy η y| ≤ 1 * Real.exp (-2 * η) := by
  have hA2 := profA2_abs_le_exp (lam := 2) (mu := 1 / 10)
    (A := balH y) (ξ := η) (by norm_num) (by norm_num) hη (by
      have hH := balH_abs_le y
      nlinarith)
  have hA1 := profA1_abs_le_exp (lam := 2) (mu := 1 / 10)
    (A := balH y) (ξ := η) (by norm_num) (by norm_num) hη
  have hH1 := balH1_abs_le y
  have hH2 := balH2_abs_le y
  have hsq := abs_sqr_le_sq hH1 (by norm_num : (0 : ℝ) ≤ 1 / 32)
  have hexp : 0 ≤ Real.exp (-2 * η) := (Real.exp_pos _).le
  have htri : |profA2 2 (1 / 10) (balH y) η * balH1 y ^ 2 +
      profA1 2 (1 / 10) (balH y) η * balH2 y| ≤
      |profA2 2 (1 / 10) (balH y) η * balH1 y ^ 2| +
        |profA1 2 (1 / 10) (balH y) η * balH2 y| := abs_add_le _ _
  have ht1 : |profA2 2 (1 / 10) (balH y) η * balH1 y ^ 2| ≤
      Real.exp (-2 * η) * (1 / 32) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul hA2 hsq (abs_nonneg _) hexp
  have ht2 : |profA1 2 (1 / 10) (balH y) η * balH2 y| ≤
      Real.exp (-2 * η) * (1 / 32) := by
    rw [abs_mul]
    exact mul_le_mul hA1 hH2 (abs_nonneg _) hexp
  calc
    |balPIRyy η y| ≤ |profA2 2 (1 / 10) (balH y) η * balH1 y ^ 2| +
        |profA1 2 (1 / 10) (balH y) η * balH2 y| := by
      simpa only [balPIRyy] using htri
    _ ≤ Real.exp (-2 * η) * (1 / 32) ^ 2 +
        Real.exp (-2 * η) * (1 / 32) := add_le_add ht1 ht2
    _ ≤ 1 * Real.exp (-2 * η) := by
      nlinarith [hexp]

lemma abs_pow_le_pow {z R : ℝ} (hz : |z| ≤ R) (_hR : 0 ≤ R) (n : ℕ) :
    |z| ^ n ≤ R ^ n := by
  have h0 : 0 ≤ |z| := abs_nonneg z
  exact pow_le_pow_left₀ h0 hz n

lemma abs_pow3_sub_le {z1 z2 R : ℝ} (h1 : |z1| ≤ R) (h2 : |z2| ≤ R)
    (hR : 0 ≤ R) :
    |z1 ^ 3 - z2 ^ 3| ≤ 3 * R ^ 2 * |z1 - z2| := by
  have hfac : z1 ^ 3 - z2 ^ 3 = (z1 - z2) * (z1 ^ 2 + z1 * z2 + z2 ^ 2) := by ring
  rw [hfac, abs_mul]
  have h1sq : |z1| ^ 2 ≤ R ^ 2 := abs_pow_le_pow h1 hR 2
  have h2sq : |z2| ^ 2 ≤ R ^ 2 := abs_pow_le_pow h2 hR 2
  have hprod : |z1| * |z2| ≤ R * R :=
    mul_le_mul h1 h2 (abs_nonneg z2) hR
  have hquad : |z1 ^ 2 + z1 * z2 + z2 ^ 2| ≤ 3 * R ^ 2 := by
    have htri : |z1 ^ 2 + z1 * z2 + z2 ^ 2| ≤
        |z1 ^ 2| + |z1 * z2| + |z2 ^ 2| := by
      have h := abs_add_le (z1 ^ 2 + z1 * z2) (z2 ^ 2)
      have h' := abs_add_le (z1 ^ 2) (z1 * z2)
      linarith
    have hsq1 : |z1 ^ 2| = |z1| ^ 2 := by rw [abs_pow]
    have hsq2 : |z2 ^ 2| = |z2| ^ 2 := by rw [abs_pow]
    have hmul : |z1 * z2| = |z1| * |z2| := abs_mul _ _
    rw [hsq1, hsq2, hmul] at htri
    have hRR : R * R = R ^ 2 := by ring
    rw [hRR] at hprod
    linarith
  calc
    |z1 - z2| * |z1 ^ 2 + z1 * z2 + z2 ^ 2|
        ≤ |z1 - z2| * (3 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
    _ = 3 * R ^ 2 * |z1 - z2| := by ring

lemma abs_pow5_sub_le {z1 z2 R : ℝ} (h1 : |z1| ≤ R) (h2 : |z2| ≤ R)
    (hR : 0 ≤ R) :
    |z1 ^ 5 - z2 ^ 5| ≤ 5 * R ^ 4 * |z1 - z2| := by
  have hfac : z1 ^ 5 - z2 ^ 5 =
      (z1 - z2) * (z1 ^ 4 + z1 ^ 3 * z2 + z1 ^ 2 * z2 ^ 2 + z1 * z2 ^ 3 + z2 ^ 4) := by
    ring
  rw [hfac, abs_mul]
  have hquad : |z1 ^ 4 + z1 ^ 3 * z2 + z1 ^ 2 * z2 ^ 2 + z1 * z2 ^ 3 + z2 ^ 4| ≤
      5 * R ^ 4 := by
    have htri : |z1 ^ 4 + z1 ^ 3 * z2 + z1 ^ 2 * z2 ^ 2 + z1 * z2 ^ 3 + z2 ^ 4| ≤
        |z1 ^ 4| + |z1 ^ 3 * z2| + |z1 ^ 2 * z2 ^ 2| +
          |z1 * z2 ^ 3| + |z2 ^ 4| := by
      have ha := abs_add_le (z1 ^ 4) (z1 ^ 3 * z2)
      have hb := abs_add_le (z1 ^ 4 + z1 ^ 3 * z2) (z1 ^ 2 * z2 ^ 2)
      have hc := abs_add_le (z1 ^ 4 + z1 ^ 3 * z2 + z1 ^ 2 * z2 ^ 2) (z1 * z2 ^ 3)
      have hd := abs_add_le (z1 ^ 4 + z1 ^ 3 * z2 + z1 ^ 2 * z2 ^ 2 + z1 * z2 ^ 3)
        (z2 ^ 4)
      linarith
    have h41 : |z1 ^ 4| = |z1| ^ 4 := by rw [abs_pow]
    have h32 : |z1 ^ 3 * z2| = |z1| ^ 3 * |z2| := by
      rw [abs_mul, abs_pow]
    have h22 : |z1 ^ 2 * z2 ^ 2| = |z1| ^ 2 * |z2| ^ 2 := by
      rw [abs_mul, abs_pow, abs_pow]
    have h13 : |z1 * z2 ^ 3| = |z1| * |z2| ^ 3 := by
      rw [abs_mul, abs_pow]
    have h42 : |z2 ^ 4| = |z2| ^ 4 := by rw [abs_pow]
    rw [h41, h32, h22, h13, h42] at htri
    have b1 : |z1| ^ 4 ≤ R ^ 4 := abs_pow_le_pow h1 hR 4
    have b2 : |z1| ^ 3 * |z2| ≤ R ^ 3 * R :=
      mul_le_mul (abs_pow_le_pow h1 hR 3) h2 (abs_nonneg z2) (pow_nonneg hR 3)
    have b3 : |z1| ^ 2 * |z2| ^ 2 ≤ R ^ 2 * R ^ 2 :=
      mul_le_mul (abs_pow_le_pow h1 hR 2) (abs_pow_le_pow h2 hR 2)
        (pow_nonneg (abs_nonneg z2) 2) (pow_nonneg hR 2)
    have b4 : |z1| * |z2| ^ 3 ≤ R * R ^ 3 :=
      mul_le_mul h1 (abs_pow_le_pow h2 hR 3) (pow_nonneg (abs_nonneg z2) 3) hR
    have b5 : |z2| ^ 4 ≤ R ^ 4 := abs_pow_le_pow h2 hR 4
    have e2 : R ^ 3 * R = R ^ 4 := by ring
    have e3 : R ^ 2 * R ^ 2 = R ^ 4 := by ring
    have e4 : R * R ^ 3 = R ^ 4 := by ring
    rw [e2] at b2
    rw [e3] at b3
    rw [e4] at b4
    linarith
  calc
    |z1 - z2| *
        |z1 ^ 4 + z1 ^ 3 * z2 + z1 ^ 2 * z2 ^ 2 + z1 * z2 ^ 3 + z2 ^ 4|
        ≤ |z1 - z2| * (5 * R ^ 4) :=
      mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
    _ = 5 * R ^ 4 * |z1 - z2| := by ring

lemma balU0_abs_le_left {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    |balU0Fun x y| ≤ x - exD.a := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have hcos := Real.abs_cos_le_one y
  have hbal : 0 ≤ balF x := by
    unfold balF
    have : 0 ≤ x - 1 := by linarith
    have : 0 ≤ 2 - x := by linarith
    positivity
  have hF : |balF x| = (1 / 20) * (x - 1) * (2 - x) := by
    rw [abs_of_nonneg hbal]
    rfl
  unfold balU0Fun
  rw [abs_mul, hF]
  have hda : exD.a = 1 := rfl
  rw [hda]
  calc
    (1 / 20) * (x - 1) * (2 - x) * |Real.cos y|
        ≤ (1 / 20) * (x - 1) * (2 - x) * 1 :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = (1 / 20) * (x - 1) * (2 - x) := by ring
    _ ≤ x - 1 := by nlinarith

lemma balU0_abs_le_right {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    |balU0Fun x y| ≤ exD.b - x := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have hcos := Real.abs_cos_le_one y
  have hbal : 0 ≤ balF x := by
    unfold balF
    have : 0 ≤ x - 1 := by linarith
    have : 0 ≤ 2 - x := by linarith
    positivity
  have hF : |balF x| = (1 / 20) * (x - 1) * (2 - x) := by
    rw [abs_of_nonneg hbal]
    rfl
  unfold balU0Fun
  rw [abs_mul, hF]
  have hdb : exD.b = 2 := rfl
  rw [hdb]
  calc
    (1 / 20) * (x - 1) * (2 - x) * |Real.cos y|
        ≤ (1 / 20) * (x - 1) * (2 - x) * 1 :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = (1 / 20) * (x - 1) * (2 - x) := by ring
    _ ≤ 2 - x := by nlinarith

lemma bal_cubic_diff_le {u p : ℝ} (hu : |u| ≤ 1) (hp : |p| ≤ 5) :
    |(u + p) ^ 3 - u ^ 3| ≤ 43 * |p| := by
  have hfac : (u + p) ^ 3 - u ^ 3 = p * (3 * u ^ 2 + 3 * u * p + p ^ 2) := by ring
  rw [hfac, abs_mul]
  have hbracket : |3 * u ^ 2 + 3 * u * p + p ^ 2| ≤ 43 := by
    have htri : |3 * u ^ 2 + 3 * u * p + p ^ 2| ≤
        |3 * u ^ 2| + |3 * u * p| + |p ^ 2| := by
      have h := abs_add_le (3 * u ^ 2 + 3 * u * p) (p ^ 2)
      have h' := abs_add_le (3 * u ^ 2) (3 * u * p)
      linarith
    have hu2 : |u| ^ 2 ≤ 1 := by
      calc
        |u| ^ 2 = |u| * |u| := by ring
        _ ≤ 1 * 1 := mul_le_mul hu hu (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hp2 : |p| ^ 2 ≤ 25 := by
      calc
        |p| ^ 2 = |p| * |p| := by ring
        _ ≤ 5 * 5 := mul_le_mul hp hp (abs_nonneg _) (by norm_num)
        _ = 25 := by norm_num
    have hup : |u| * |p| ≤ 5 := by
      calc
        |u| * |p| ≤ 1 * 5 := mul_le_mul hu hp (abs_nonneg _) (by norm_num)
        _ = 5 := by norm_num
    have h1 : |3 * u ^ 2| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : |u ^ 2| ≤ 1 := by simpa [abs_pow] using hu2
      linarith
    have h2 : |3 * u * p| ≤ 15 := by
      have hassoc : 3 * u * p = 3 * (u * p) := by ring
      rw [hassoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul]
      linarith
    have h3 : |p ^ 2| ≤ 25 := by simpa [abs_pow] using hp2
    linarith
  calc
    |p| * |3 * u ^ 2 + 3 * u * p + p ^ 2| ≤ |p| * 43 :=
      mul_le_mul_of_nonneg_left hbracket (abs_nonneg _)
    _ = 43 * |p| := by ring

lemma bal_cubic_cross_le {u p : ℝ} (hu : |u| ≤ 1) (hp : |p| ≤ 5) :
    |(u + p) ^ 3 - u ^ 3 - p ^ 3| ≤ 18 * (|u| * |p|) := by
  have hfac : (u + p) ^ 3 - u ^ 3 - p ^ 3 = u * p * (3 * u + 3 * p) := by ring
  rw [hfac, abs_mul]
  have hbracket : |3 * u + 3 * p| ≤ 18 := by
    have h := abs_add_le (3 * u) (3 * p)
    have hu' : |3 * u| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hp' : |3 * p| ≤ 15 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  calc
    |u * p| * |3 * u + 3 * p| ≤ (|u| * |p|) * 18 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hbracket (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 18 * (|u| * |p|) := by ring

lemma bal_quintic_cross_le {u p : ℝ} (hu : |u| ≤ 1) (hp : |p| ≤ 5) :
    |(u + p) ^ 5 - u ^ 5 - p ^ 5| ≤ 930 * (|u| * |p|) := by
  have hfac : (u + p) ^ 5 - u ^ 5 - p ^ 5 =
      u * p * (5 * u ^ 3 + 10 * u ^ 2 * p + 10 * u * p ^ 2 + 5 * p ^ 3) := by ring
  rw [hfac, abs_mul]
  have hbracket : |5 * u ^ 3 + 10 * u ^ 2 * p + 10 * u * p ^ 2 + 5 * p ^ 3| ≤ 930 := by
    have htri : |5 * u ^ 3 + 10 * u ^ 2 * p + 10 * u * p ^ 2 + 5 * p ^ 3| ≤
        |5 * u ^ 3| + |10 * u ^ 2 * p| + |10 * u * p ^ 2| + |5 * p ^ 3| := by
      have ha := abs_add_le (5 * u ^ 3) (10 * u ^ 2 * p)
      have hb := abs_add_le (5 * u ^ 3 + 10 * u ^ 2 * p) (10 * u * p ^ 2)
      have hc := abs_add_le (5 * u ^ 3 + 10 * u ^ 2 * p + 10 * u * p ^ 2) (5 * p ^ 3)
      linarith
    have hu3 : |u| ^ 3 ≤ 1 := by
      calc
        |u| ^ 3 = |u| * |u| ^ 2 := by ring
        _ ≤ 1 * 1 := by
          apply mul_le_mul hu _ (pow_nonneg (abs_nonneg _) 2) (by norm_num)
          calc
            |u| ^ 2 = |u| * |u| := by ring
            _ ≤ 1 * 1 := mul_le_mul hu hu (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        _ = 1 := by norm_num
    have hu2 : |u| ^ 2 ≤ 1 := by
      calc
        |u| ^ 2 = |u| * |u| := by ring
        _ ≤ 1 * 1 := mul_le_mul hu hu (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hp3 : |p| ^ 3 ≤ 125 := by
      calc
        |p| ^ 3 = |p| * |p| ^ 2 := by ring
        _ ≤ 5 * 25 := by
          apply mul_le_mul hp _ (pow_nonneg (abs_nonneg _) 2) (by norm_num)
          calc
            |p| ^ 2 = |p| * |p| := by ring
            _ ≤ 5 * 5 := mul_le_mul hp hp (abs_nonneg _) (by norm_num)
            _ = 25 := by norm_num
        _ = 125 := by norm_num
    have hp2 : |p| ^ 2 ≤ 25 := by
      calc
        |p| ^ 2 = |p| * |p| := by ring
        _ ≤ 5 * 5 := mul_le_mul hp hp (abs_nonneg _) (by norm_num)
        _ = 25 := by norm_num
    have hp1 : |p| ≤ 5 := hp
    have h1 : |5 * u ^ 3| ≤ 5 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have : |u ^ 3| ≤ 1 := by simpa [abs_pow] using hu3
      linarith
    have h2 : |10 * u ^ 2 * p| ≤ 50 := by
      have hassoc : 10 * u ^ 2 * p = 10 * (u ^ 2 * p) := by ring
      rw [hassoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_mul]
      have hu2' : |u ^ 2| ≤ 1 := by simpa [abs_pow] using hu2
      have hmul : |u ^ 2| * |p| ≤ 1 * 5 :=
        mul_le_mul hu2' hp (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |10 * u * p ^ 2| ≤ 250 := by
      have hassoc : 10 * u * p ^ 2 = 10 * (u * (p ^ 2)) := by ring
      rw [hassoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_mul]
      have hp2' : |p ^ 2| ≤ 25 := by simpa [abs_pow] using hp2
      have hmul : |u| * |p ^ 2| ≤ 1 * 25 :=
        mul_le_mul hu hp2' (abs_nonneg _) (by norm_num)
      linarith
    have h4 : |5 * p ^ 3| ≤ 625 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have : |p ^ 3| ≤ 125 := by simpa [abs_pow] using hp3
      linarith
    linarith
  calc
    |u * p| * |5 * u ^ 3 + 10 * u ^ 2 * p + 10 * u * p ^ 2 + 5 * p ^ 3| ≤
        (|u| * |p|) * 930 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hbracket (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 930 * (|u| * |p|) := by ring

lemma balU0_zero_left (y : ℝ) : balU0Fun exD.a y = 0 := by
  have ha : exD.a = 1 := rfl
  rw [ha]
  unfold balU0Fun balF
  norm_num

lemma balU0_zero_right (y : ℝ) : balU0Fun exD.b y = 0 := by
  have hb : exD.b = 2 := rfl
  rw [hb]
  unfold balU0Fun balF
  norm_num

lemma balU0_outer {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    totalB balancedSD x y (balU0Fun x y) = totalF balancedSD x y := by
  have hxI : x ∈ Set.Icc exD.a exD.b := hx
  dsimp only [totalF, totalB, balancedSD]
  unfold balFdata
  rw [eval_add, balN_eval, eval_balU0Wq hx y]
  ring

lemma bal_totalB_lip {x y z1 z2 : ℝ} (hx : x ∈ exD.closed)
    (hz1 : |z1| ≤ 5) (hz2 : |z2| ≤ 5) :
    |totalB balancedSD x y z1 - totalB balancedSD x y z2| ≤
      1000 * |z1 - z2| := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have ha0 : 0 ≤ 7 / 20 + 3 / 10 * (x - 1) := by linarith
  have hahi : 7 / 20 + 3 / 10 * (x - 1) ≤ 13 / 20 := by linarith
  have hb0 : 0 ≤ (3 / 100 : ℝ) := by norm_num
  have h3 := abs_pow3_sub_le (z1 := z1) (z2 := z2) (R := 5)
    hz1 hz2 (by norm_num)
  have h5 := abs_pow5_sub_le (z1 := z1) (z2 := z2) (R := 5)
    hz1 hz2 (by norm_num)
  have hdiff : totalB balancedSD x y z1 - totalB balancedSD x y z2 =
      (z1 - z2) + (7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3) +
        (3 / 100) * (z1 ^ 5 - z2 ^ 5) := by
    dsimp only [totalB, balancedSD]
    unfold balNpt
    ring
  rw [hdiff]
  have htri1 := abs_add_le ((z1 - z2) +
    (7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3))
    ((3 / 100) * (z1 ^ 5 - z2 ^ 5))
  have htri2 := abs_add_le (z1 - z2)
    ((7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3))
  have htri : |(z1 - z2) + (7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3) +
        (3 / 100) * (z1 ^ 5 - z2 ^ 5)| ≤
      |z1 - z2| +
        |(7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3)| +
        |(3 / 100) * (z1 ^ 5 - z2 ^ 5)| := by linarith
  have hA : |(7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3)| ≤
      (13 / 20) * (75 * |z1 - z2|) := by
    rw [abs_mul, abs_of_nonneg ha0]
    have h3' : |z1 ^ 3 - z2 ^ 3| ≤ 75 * |z1 - z2| := by
      calc
        |z1 ^ 3 - z2 ^ 3| ≤ 3 * 5 ^ 2 * |z1 - z2| := h3
        _ = 75 * |z1 - z2| := by norm_num
    exact mul_le_mul hahi h3' (abs_nonneg _) (by norm_num)
  have hB : |(3 / 100) * (z1 ^ 5 - z2 ^ 5)| ≤
      (3 / 100) * (3125 * |z1 - z2|) := by
    rw [abs_mul, abs_of_nonneg hb0]
    have h5' : |z1 ^ 5 - z2 ^ 5| ≤ 3125 * |z1 - z2| := by
      calc
        |z1 ^ 5 - z2 ^ 5| ≤ 5 * 5 ^ 4 * |z1 - z2| := h5
        _ = 3125 * |z1 - z2| := by norm_num
    exact mul_le_mul (by norm_num) h5' (abs_nonneg _) (by norm_num)
  have hdz : 0 ≤ |z1 - z2| := abs_nonneg _
  calc
    |(z1 - z2) + (7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3) +
        (3 / 100) * (z1 ^ 5 - z2 ^ 5)|
        ≤ |z1 - z2| +
          |(7 / 20 + 3 / 10 * (x - 1)) * (z1 ^ 3 - z2 ^ 3)| +
          |(3 / 100) * (z1 ^ 5 - z2 ^ 5)| := htri
    _ ≤ |z1 - z2| + (13 / 20) * (75 * |z1 - z2|) +
          (3 / 100) * (3125 * |z1 - z2|) :=
      add_le_add (add_le_add (le_refl _) hA) hB
    _ = (1 + (13 / 20) * 75 + (3 / 100) * 3125) * |z1 - z2| := by ring
    _ ≤ 1000 * |z1 - z2| := by nlinarith

lemma bal_totalB_mix_left {x y p : ℝ} (hx : x ∈ exD.closed)
    (hp : |p| ≤ 5) :
    |(totalB balancedSD x y (balU0Fun x y + p) -
        totalB balancedSD x y (balU0Fun x y)) -
      (totalB balancedSD exD.a y (balU0Fun exD.a y + p) -
        totalB balancedSD exD.a y (balU0Fun exD.a y))| ≤
      1000 * (x - exD.a) * |p| := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have ha0 : exD.a = 1 := rfl
  have hu1 : |balU0Fun x y| ≤ 1 := by
    have h := balU0_abs_le_left hx y
    linarith
  have hu_nonneg : 0 ≤ |balU0Fun x y| := abs_nonneg _
  have hu_left := balU0_abs_le_left hx y
  have hA := bal_cubic_diff_le (u := balU0Fun x y) (p := p) hu1 hp
  have hC3 := bal_cubic_cross_le (u := balU0Fun x y) (p := p) hu1 hp
  have hC5 := bal_quintic_cross_le (u := balU0Fun x y) (p := p) hu1 hp
  have hdiff : (totalB balancedSD x y (balU0Fun x y + p) -
        totalB balancedSD x y (balU0Fun x y)) -
      (totalB balancedSD exD.a y (balU0Fun exD.a y + p) -
        totalB balancedSD exD.a y (balU0Fun exD.a y)) =
      ((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3) +
        (7 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3) +
        (3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5) := by
    dsimp only [totalB, balancedSD]
    unfold balNpt
    rw [balU0_zero_left y, ha0]
    ring
  rw [hdiff]
  have htri1 := abs_add_le
    (((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
        ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3) +
      (7 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3))
    ((3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5))
  have htri2 := abs_add_le
    (((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
        ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3))
    ((7 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3))
  have htri : |((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3) +
        (7 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3) +
        (3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      |((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3)| +
        |(7 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3)| +
        |(3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5)| := by
    linarith
  have hpa : 0 ≤ (7 / 20 + 3 / 10 * (x - 1)) - 7 / 20 := by linarith
  have hxda : 0 ≤ x - exD.a := by
    have ha0 : exD.a = 1 := rfl
    rw [ha0]; linarith
  have hcoef : |(7 / 20 + 3 / 10 * (x - 1)) - 7 / 20| = 3 / 10 * (x - exD.a) := by
    have heq : (7 / 20 + 3 / 10 * (x - 1)) - 7 / 20 = 3 / 10 * (x - exD.a) := by
      have ha0 : exD.a = 1 := rfl
      rw [ha0]; ring
    rw [heq, abs_of_nonneg (by nlinarith)]
  have h1 : |((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
      ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3)| ≤
      (3 / 10 * (x - exD.a)) * (43 * |p|) := by
    rw [abs_mul, hcoef]
    exact mul_le_mul_of_nonneg_left hA (by nlinarith)
  have h2 : |(7 / 20) * ((balU0Fun x y + p) ^ 3 -
      (balU0Fun x y) ^ 3 - p ^ 3)| ≤
      (7 / 20) * (18 * (|balU0Fun x y| * |p|)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20)]
    exact mul_le_mul_of_nonneg_left hC3 (by norm_num)
  have h3 : |(3 / 100) * ((balU0Fun x y + p) ^ 5 -
      (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      (3 / 100) * (930 * (|balU0Fun x y| * |p|)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]
    exact mul_le_mul_of_nonneg_left hC5 (by norm_num)
  have hxp : 0 ≤ (x - exD.a) * |p| := mul_nonneg hxda (abs_nonneg p)
  have h2' : |(7 / 20) * ((balU0Fun x y + p) ^ 3 -
      (balU0Fun x y) ^ 3 - p ^ 3)| ≤
      (7 / 20) * (18 * ((x - exD.a) * |p|)) := by
    refine h2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hu_left (abs_nonneg p)
  have h3' : |(3 / 100) * ((balU0Fun x y + p) ^ 5 -
      (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      (3 / 100) * (930 * ((x - exD.a) * |p|)) := by
    refine h3.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hu_left (abs_nonneg p)
  rw [ha0]
  refine htri.trans ?_
  have hsum : |((7 / 20 + 3 / 10 * (x - 1)) - 7 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3)| +
        |(7 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3)| +
        |(3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      (3 / 10 * (x - exD.a)) * (43 * |p|) +
          (7 / 20) * (18 * ((x - exD.a) * |p|)) +
          (3 / 100) * (930 * ((x - exD.a) * |p|)) :=
    add_le_add (add_le_add h1 h2') h3'
  refine hsum.trans ?_
  nlinarith [hxp]

lemma bal_totalB_mix_right {x y p : ℝ} (hx : x ∈ exD.closed)
    (hp : |p| ≤ 5) :
    |(totalB balancedSD x y (balU0Fun x y + p) -
        totalB balancedSD x y (balU0Fun x y)) -
      (totalB balancedSD exD.b y (balU0Fun exD.b y + p) -
        totalB balancedSD exD.b y (balU0Fun exD.b y))| ≤
      1000 * (exD.b - x) * |p| := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have hb1 : exD.b = 2 := rfl
  have hxdb : 0 ≤ exD.b - x := by rw [hb1]; linarith
  have hu1 : |balU0Fun x y| ≤ 1 := by
    have h := balU0_abs_le_right hx y
    have hle : exD.b - x ≤ 1 := by rw [hb1]; linarith
    linarith
  have hu_right := balU0_abs_le_right hx y
  have hA := bal_cubic_diff_le (u := balU0Fun x y) (p := p) hu1 hp
  have hC3 := bal_cubic_cross_le (u := balU0Fun x y) (p := p) hu1 hp
  have hC5 := bal_quintic_cross_le (u := balU0Fun x y) (p := p) hu1 hp
  have hdiff : (totalB balancedSD x y (balU0Fun x y + p) -
        totalB balancedSD x y (balU0Fun x y)) -
      (totalB balancedSD exD.b y (balU0Fun exD.b y + p) -
        totalB balancedSD exD.b y (balU0Fun exD.b y)) =
      ((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3) +
        (13 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3) +
        (3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5) := by
    dsimp only [totalB, balancedSD]
    unfold balNpt
    rw [balU0_zero_right y, hb1]
    norm_num
    ring
  rw [hdiff]
  have htri1 := abs_add_le
    (((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
        ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3) +
      (13 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3))
    ((3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5))
  have htri2 := abs_add_le
    (((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
        ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3))
    ((13 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3))
  have htri : |((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3) +
        (13 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3) +
        (3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      |((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3)| +
        |(13 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3)| +
        |(3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5)| := by
    linarith
  have hcoef : |(7 / 20 + 3 / 10 * (x - 1)) - 13 / 20| = 3 / 10 * (exD.b - x) := by
    have heq : (7 / 20 + 3 / 10 * (x - 1)) - 13 / 20 = -(3 / 10 * (exD.b - x)) := by
      have hb1 : exD.b = 2 := rfl
      rw [hb1]; ring
    rw [heq, abs_neg, abs_of_nonneg (by have hb1 : exD.b = 2 := rfl; rw [hb1]; nlinarith)]
  have h1 : |((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
      ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3)| ≤
      (3 / 10 * (exD.b - x)) * (43 * |p|) := by
    rw [abs_mul, hcoef]
    exact mul_le_mul_of_nonneg_left hA (by nlinarith)
  have h2 : |(13 / 20) * ((balU0Fun x y + p) ^ 3 -
      (balU0Fun x y) ^ 3 - p ^ 3)| ≤
      (13 / 20) * (18 * (|balU0Fun x y| * |p|)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 20)]
    exact mul_le_mul_of_nonneg_left hC3 (by norm_num)
  have h3 : |(3 / 100) * ((balU0Fun x y + p) ^ 5 -
      (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      (3 / 100) * (930 * (|balU0Fun x y| * |p|)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]
    exact mul_le_mul_of_nonneg_left hC5 (by norm_num)
  have h2' : |(13 / 20) * ((balU0Fun x y + p) ^ 3 -
      (balU0Fun x y) ^ 3 - p ^ 3)| ≤
      (13 / 20) * (18 * ((exD.b - x) * |p|)) := by
    refine h2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hu_right (abs_nonneg p)
  have h3' : |(3 / 100) * ((balU0Fun x y + p) ^ 5 -
      (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      (3 / 100) * (930 * ((exD.b - x) * |p|)) := by
    refine h3.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hu_right (abs_nonneg p)
  rw [hb1]
  refine htri.trans ?_
  have hxp : 0 ≤ (exD.b - x) * |p| := mul_nonneg (by linarith) (abs_nonneg p)
  have hsum : |((7 / 20 + 3 / 10 * (x - 1)) - 13 / 20) *
          ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3)| +
        |(13 / 20) * ((balU0Fun x y + p) ^ 3 - (balU0Fun x y) ^ 3 - p ^ 3)| +
        |(3 / 100) * ((balU0Fun x y + p) ^ 5 - (balU0Fun x y) ^ 5 - p ^ 5)| ≤
      (3 / 10 * (exD.b - x)) * (43 * |p|) +
          (13 / 20) * (18 * ((exD.b - x) * |p|)) +
          (3 / 100) * (930 * ((exD.b - x) * |p|)) :=
    add_le_add (add_le_add h1 h2') h3'
  refine hsum.trans ?_
  nlinarith [hxp]

lemma balU0_abs_le_80 {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    |balU0Fun x y| ≤ 1 / 80 := by
  have hcos := Real.abs_cos_le_one y
  have hF := balF_abs_le hx
  unfold balU0Fun
  rw [abs_mul]
  calc
    |balF x| * |Real.cos y| ≤ (1 / 80) * 1 :=
      mul_le_mul hF hcos (abs_nonneg _) (by norm_num)
    _ = 1 / 80 := by ring

def balancedCD : AnnulusBalancedNonlinearData balancedSD where
  u0 := balU0Fun
  u0Jet := balU0Jet
  houter := fun x hx y => balU0_outer hx y
  M_u0 := 1 / 20
  M_ux := 1 / 20
  M_uxx := 1 / 10
  M_uyy := 1 / 20
  hM_u0 := by norm_num
  hM_ux := by norm_num
  hM_uxx := by norm_num
  hM_uyy := by norm_num
  hu0_bound := by
    intro x hx y
    have h := balU0_abs_le_80 hx y
    linarith
  hux_bound := by
    intro x hx y
    have hF := balF'_abs_le hx
    have hcos := Real.abs_cos_le_one y
    change |balF' x * Real.cos y| ≤ 1 / 20
    rw [abs_mul]
    calc
      |balF' x| * |Real.cos y| ≤ (1 / 20) * 1 :=
        mul_le_mul hF hcos (abs_nonneg _) (by norm_num)
      _ = 1 / 20 := by ring
  huxx_bound := by
    intro x hx y
    have hF := balF''_abs_le x
    have hcos := Real.abs_cos_le_one y
    change |balF'' x * Real.cos y| ≤ 1 / 10
    rw [abs_mul]
    calc
      |balF'' x| * |Real.cos y| ≤ (1 / 10) * 1 :=
        mul_le_mul hF hcos (abs_nonneg _) (by norm_num)
      _ = 1 / 10 := by ring
  huyy_bound := by
    intro x hx y
    have hF := balF_abs_le hx
    have hcos := Real.abs_cos_le_one y
    change |balF x * -Real.cos y| ≤ 1 / 20
    rw [abs_mul, abs_neg]
    calc
      |balF x| * |Real.cos y| ≤ (1 / 80) * 1 :=
        mul_le_mul hF hcos (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 20 := by norm_num
  PIL := balPIL
  PILx := balPILx
  PILxx := balPILxx
  PILy := balPILy
  PILyy := balPILyy
  hPIL_dx := balPIL_dx
  hPIL_dxx := balPIL_dxx
  hPIL_dy := balPIL_dy
  hPIL_dyy := balPIL_dyy
  hPIL_cont := balPIL_cont
  hPIL_periodic := balPIL_periodic
  hPIL_zero := balPIL_zero
  hPIL_ode := balPIL_ode
  PIR := balPIR
  PIRx := balPIRx
  PIRxx := balPIRxx
  PIRy := balPIRy
  PIRyy := balPIRyy
  hPIR_dx := balPIR_dx
  hPIR_dxx := balPIR_dxx
  hPIR_dy := balPIR_dy
  hPIR_dyy := balPIR_dyy
  hPIR_cont := balPIR_cont
  hPIR_periodic := balPIR_periodic
  hPIR_zero := balPIR_zero
  hPIR_ode := balPIR_ode
  κL := 1 / 2
  κR := 2
  ML := 1
  MR := 3
  hκL := by norm_num
  hκR := by norm_num
  hML := by norm_num
  hMR := by norm_num
  hPIL_decay := balPIL_decay_bound
  hPILx_decay := balPILx_decay_bound
  hPILyy_decay := balPILyy_decay_bound
  hPIR_decay := by
    intro η y hη
    have h := balPIR_decay_bound η y hη
    have hexp : 0 ≤ Real.exp (-2 * η) := (Real.exp_pos _).le
    nlinarith
  hPIRx_decay := balPIRx_decay_bound
  hPIRyy_decay := by
    intro η y hη
    have h := balPIRyy_decay_bound η y hη
    have hexp : 0 ≤ Real.exp (-2 * η) := (Real.exp_pos _).le
    nlinarith
  L_a := 0
  hL_a := by norm_num
  hdrift_left := by
    intro x hx
    change |(3 / 2 : ℝ) - 3 / 2| ≤ 0 * (x - exD.a)
    norm_num
  hdrift_right := by
    intro x hx
    change |(3 / 2 : ℝ) - 3 / 2| ≤ 0 * (exD.b - x)
    norm_num
  M_a := 3 / 2
  hM_a := by norm_num
  hdrift_bound := by
    intro x hx
    change |(3 / 2 : ℝ)| ≤ 3 / 2
    norm_num
  R_B := 5
  hR_B := by norm_num
  hRB_u0 := by norm_num
  hRB_L := by norm_num
  hRB_R := by norm_num
  hRB_sum := by norm_num
  L_Bu := 1000
  L_mix := 1000
  hL_Bu := by norm_num
  hL_mix := by norm_num
  hB_lip := by
    intro x hx y z1 z2 hz1 hz2
    exact bal_totalB_lip hx hz1 hz2
  hB_mix_left := by
    intro x hx y p hp
    exact bal_totalB_mix_left hx hp
  hB_mix_right := by
    intro x hx y p hp
    exact bal_totalB_mix_right hx hp

/-! ### Positive Example 2: strong outflow nonlinear layer -/

lemma strong_constCM_half_norm : ‖constCM (1 / 2)‖ ≤ 1 / 2 := by
  have h := norm_constCM_le (1 / 2)
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  simpa only [habs] using h

def strongBeta (m : ℕ) : Wq 2 exD :=
  if m = 2 then singleC (q := 2) (D := exD) 0 (constCM (1 / 2)) else 0

def strongN : Wq 2 exD → Wq 2 exD := polyReaction 3 strongBeta
def strongNpt (_x : ℝ) (_y : ℝ) (z : ℝ) : ℝ := (1 / 2) * z ^ 3

lemma sum_range_three (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range 3, f m) = f 0 + f 1 + f 2 := by
  norm_num [Finset.sum_range_succ]

lemma norm_strongBeta_two_le : ‖strongBeta 2‖ ≤ 1 / 2 := by
  unfold strongBeta
  norm_num
  rw [norm_weighted_singleC]
  have hw : weight 2 0 = 1 := by norm_num [weight]
  rw [hw, one_mul]
  exact strong_constCM_half_norm

lemma strongN_bound_field : ∀ u : Wq 2 exD, ‖u‖ ≤ 7 / 10 →
    ‖strongN u‖ ≤ 343 / 2000 := by
  intro u hu
  unfold strongN
  have h := polyReaction_norm_le 3 strongBeta u hu (by norm_num)
  refine h.trans ?_
  rw [sum_range_three]
  have h0 : strongBeta 0 = 0 := by norm_num [strongBeta]
  have h1 : strongBeta 1 = 0 := by norm_num [strongBeta]
  rw [h0, h1]
  simp only [norm_zero, zero_mul, zero_add]
  have h2 := norm_strongBeta_two_le
  have ht : ‖strongBeta 2‖ * (7 / 10 : ℝ) ^ (2 + 1) ≤ (1 / 2) * ((7 / 10 : ℝ) ^ 3) := by
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc
    ‖strongBeta 2‖ * (7 / 10 : ℝ) ^ (2 + 1)
        ≤ (1 / 2) * ((7 / 10 : ℝ) ^ 3) := ht
    _ = 343 / 2000 := by norm_num

lemma strongN_lip_field :
    ∀ u v : Wq 2 exD, ‖u‖ ≤ 7 / 10 → ‖v‖ ≤ 7 / 10 →
      ‖strongN u - strongN v‖ ≤ (147 / 200) * ‖u - v‖ := by
  intro u v hu hv
  unfold strongN
  have h := polyReaction_lipschitz 3 strongBeta u v hu hv (by norm_num)
  refine h.trans ?_
  rw [sum_range_three]
  have h0 : strongBeta 0 = 0 := by norm_num [strongBeta]
  have h1 : strongBeta 1 = 0 := by norm_num [strongBeta]
  rw [h0, h1]
  simp only [norm_zero, zero_mul, zero_add]
  have h2 := norm_strongBeta_two_le
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht : ‖strongBeta 2‖ * ((((2 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) ^ 2) ≤
      147 / 200 := by
    calc
      ‖strongBeta 2‖ * ((((2 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) ^ 2)
          ≤ (1 / 2) * ((((2 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 147 / 200 := by norm_num
  exact ht

lemma strongN_eval (u : Wq 2 exD) (x y : ℝ) :
    eval (strongN u) x y = strongNpt x y (eval u x y) := by
  unfold strongN strongNpt
  rw [eval_polyReaction, sum_range_three]
  by_cases hx : x ∈ exD.closed
  · have hxI : x ∈ Set.Icc exD.a exD.b := hx
    have e0 : eval (strongBeta 0) x y = 0 := by simp [strongBeta, eval_zero]
    have e1 : eval (strongBeta 1) x y = 0 := by simp [strongBeta, eval_zero]
    have e2 : eval (strongBeta 2) x y = 1 / 2 := by
      simp only [strongBeta]
      norm_num
      rw [eval_singleC 0 (constCM (1 / 2)) hxI y, constCM_apply]
      norm_num
    rw [e0, e1, e2]
    ring
  · have hxI : x ∉ Set.Icc exD.a exD.b := hx
    have e0 : eval (strongBeta 0) x y = 0 := by simp [strongBeta, eval_zero]
    have e1 : eval (strongBeta 1) x y = 0 := by simp [strongBeta, eval_zero]
    have e2 : eval (strongBeta 2) x y = 0 := by
      simp only [strongBeta]
      norm_num
      exact eval_singleC_out 0 (constCM (1 / 2)) hxI y
    have huout : eval u x y = 0 := by unfold eval; rw [dite_eq_right hxI]
    rw [e0, e1, e2]
    simp only [zero_mul, add_zero]
    rw [huout]
    norm_num

lemma strongU0_deriv (x : ℝ) : HasDerivAt (fun z : ℝ => (z - 1) / 8) (1 / 8) x := by
  have h := ((hasDerivAt_id x).sub_const 1).div_const 8
  have hfun : (fun z : ℝ => (z - 1) / 8) = fun z => (id z - 1) / 8 := rfl
  rw [hfun]
  exact h.congr_deriv (by norm_num)

lemma strongU0_deriv2 (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 / 8 : ℝ)) 0 x :=
  hasDerivAt_const x (1 / 8 : ℝ)

def strongU0Fun (x _y : ℝ) : ℝ := ((x - 1) / 8) * 1

def strongU0Jet : StripEllipticJet2D (exAnnulus.toStrip) strongU0Fun :=
  stripJetSep (S := exAnnulus.toStrip)
    (fun x : ℝ => (x - 1) / 8) (fun _ => 1 / 8) (fun _ => 0)
    strongU0_deriv strongU0_deriv2
    (fun _ : ℝ => 1) (fun _ => 0) (fun _ => 0)
    (fun y => hasDerivAt_const y (1 : ℝ))
    (fun y => hasDerivAt_const y (0 : ℝ))
    (by intro y; rfl)

def strongFfun (x : ℝ) : ℝ := 3 / 16 + (x - 1) / 8 + (x - 1) ^ 3 / 1024

lemma strongFfun_cont : Continuous strongFfun := by
  unfold strongFfun
  fun_prop

def strongFCM : CC exD :=
  closedMap (D := exD) (f := strongFfun) strongFfun_cont.continuousOn

lemma strongFCM_apply (x : Set.Icc exD.a exD.b) :
    strongFCM x = strongFfun (x : ℝ) := by
  change closedMap (D := exD) (f := strongFfun) strongFfun_cont.continuousOn x = _
  exact closedMap_apply strongFfun_cont.continuousOn x

lemma strongFCM_norm_le : ‖strongFCM‖ ≤ 321 / 1024 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x
  rw [Real.norm_eq_abs, strongFCM_apply]
  have hx0 : (1 : ℝ) ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 2 := x.2.2
  have hu0 : 0 ≤ (x : ℝ) - 1 := by linarith
  have hu1 : (x : ℝ) - 1 ≤ 1 := by linarith
  have hx3 : ((x : ℝ) - 1) ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have hnon : 0 ≤ strongFfun x := by
    unfold strongFfun
    nlinarith [pow_nonneg hu0 3]
  rw [abs_of_nonneg hnon]
  unfold strongFfun
  nlinarith [hu0, hu1, pow_nonneg hu0 3, hx3]

def strongFWq : Wq 2 exD := singleC (q := 2) (D := exD) 0 strongFCM

lemma eval_strongFWq {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    eval strongFWq x y = strongFfun x := by
  unfold strongFWq
  rw [eval_singleC 0 strongFCM hx y, strongFCM_apply ⟨x, hx⟩]
  norm_num

lemma norm_strongFWq_le : ‖strongFWq‖ ≤ 321 / 1024 := by
  unfold strongFWq
  rw [norm_weighted_singleC]
  have hw : weight 2 0 = 1 := by norm_num [weight]
  rw [hw, one_mul]
  exact strongFCM_norm_le

lemma strongF_abs_le_one {x : ℝ} (hx : x ∈ exD.closed) : |strongFfun x| ≤ 1 := by
  have hx0 : 1 ≤ x := hx.1
  have hx1 : x ≤ 2 := hx.2
  have hu0 : 0 ≤ x - 1 := by linarith
  have hu1 : x - 1 ≤ 1 := by linarith
  have hx3 : (x - 1) ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have hnon : 0 ≤ strongFfun x := by
    unfold strongFfun
    nlinarith [pow_nonneg hu0 3]
  rw [abs_of_nonneg hnon]
  unfold strongFfun
  nlinarith [hu0, hu1, hx3]

def strongSD : AnnulusSemilinearData exAnnulus 2 where
  c := 1
  c0 := 1
  hc := by norm_num
  hc0 := by norm_num
  drift := fun _ => 3 / 2
  hdrift := by
    have h : ContDiff ℝ 1 (fun _ : ℝ => (3 / 2 : ℝ)) := contDiff_const
    exact h.contDiffOn
  F := strongFWq
  B := strongBoundary
  N := strongN
  N_pt := strongNpt
  hN_eval := strongN_eval
  R := 7 / 10
  M := 343 / 2000
  L := 147 / 200
  hR := by norm_num
  hM := by norm_num
  hL := by norm_num
  hN_bound := strongN_bound_field
  hN_lip := strongN_lip_field
  hLinBase := by
    rw [bdyNorm_strong]
    have hF := norm_strongFWq_le
    norm_num at hF ⊢
    linarith
  hLc := by norm_num
  hmono := by
    intro x hx y z w hzw
    have hstrict := strictMono_bal_poly (1 / 2) 0 (by norm_num) (by norm_num) hzw
    change (1 : ℝ) * z + (1 / 2) * z ^ 3 < (1 : ℝ) * w + (1 / 2) * w ^ 3
    have hz : (1 : ℝ) * z + (1 / 2) * z ^ 3 =
        z + (1 / 2) * z ^ 3 + 0 * z ^ 5 := by ring
    have hw : (1 : ℝ) * w + (1 / 2) * w ^ 3 =
        w + (1 / 2) * w ^ 3 + 0 * w ^ 5 := by ring
    rw [hz, hw]
    exact hstrict
  hBlower := by
    intro x hx y z w hwz
    have h3le : w ^ 3 ≤ z ^ 3 :=
      (show Odd 3 by norm_num).strictMono_pow.monotone hwz
    have hA : 0 ≤ (1 / 2) * (z ^ 3 - w ^ 3) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr h3le)
    unfold strongNpt
    nlinarith [hwz, hA]

lemma strong_outer_eq {x : ℝ} (hx : x ∈ exD.closed) (y : ℝ) :
    (3 / 2) * (strongU0Jet.ux x y) +
      totalB strongSD x y (strongU0Fun x y) = totalF strongSD x y := by
  dsimp only [totalF, totalB, strongSD]
  rw [eval_strongFWq hx y]
  have hux : strongU0Jet.ux x y = 1 / 8 := by
    unfold strongU0Jet stripJetSep
    ring
  rw [hux]
  unfold strongNpt
  change (3 / 2) * (1 / 8) +
      (1 * strongU0Fun x y + (1 / 2) * (strongU0Fun x y) ^ 3) = strongFfun x
  unfold strongU0Fun strongFfun
  ring

def strongHfun (y : ℝ) : ℝ := 1 / 16 + (1 / 64) * Real.sin y
def strongHjump (y : ℝ) : ℝ := -(1 / 16) + (1 / 64) * Real.sin y
def strongHjump_y (y : ℝ) : ℝ := (1 / 64) * Real.cos y
def strongHjump_yy (y : ℝ) : ℝ := -(1 / 64) * Real.sin y

lemma strongHjump_deriv (y : ℝ) :
    HasDerivAt strongHjump (strongHjump_y y) y := by
  have h := (Real.hasDerivAt_sin y).const_mul (1 / 64)
  have h' : HasDerivAt (fun z : ℝ => (1 / 64) * Real.sin z)
      ((1 / 64) * Real.cos y) y := h
  have hfun : strongHjump = fun z : ℝ => -(1 / 16) + (1 / 64) * Real.sin z := by
    funext z; unfold strongHjump; ring
  rw [hfun]
  have hconst := h'.const_add (-(1 / 16) : ℝ)
  exact hconst

lemma strongHjump_deriv2 (y : ℝ) :
    HasDerivAt strongHjump_y (strongHjump_yy y) y := by
  have h := (Real.hasDerivAt_cos y).const_mul (1 / 64)
  have h' : HasDerivAt (fun z : ℝ => (1 / 64) * Real.cos z)
      ((1 / 64) * -Real.sin y) y := h
  have hfun : strongHjump_y = fun z : ℝ => (1 / 64) * Real.cos z := rfl
  rw [hfun]
  have hder : (1 / 64) * -Real.sin y = strongHjump_yy y := by
    unfold strongHjump_yy; ring
  exact h'.congr_deriv hder

lemma strongHjump_abs_le (y : ℝ) : |strongHjump y| ≤ 5 / 64 := by
  have hsin := Real.abs_sin_le_one y
  have h1 : |(1 / 64) * Real.sin y| ≤ 1 / 64 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    nlinarith [abs_nonneg (Real.sin y), hsin]
  have h := abs_add_le (-(1 / 16)) ((1 / 64) * Real.sin y)
  have hneg : |-(1 / 16 : ℝ)| = 1 / 16 := by rw [abs_neg]; norm_num
  rw [hneg] at h
  unfold strongHjump
  linarith

lemma strongHjump_yy_abs_le (y : ℝ) : |strongHjump_yy y| ≤ 1 / 64 := by
  have hsin := Real.abs_sin_le_one y
  unfold strongHjump_yy
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
  nlinarith [abs_nonneg (Real.sin y), hsin]

lemma strong_totalB_lip {x y z1 z2 : ℝ}
    (hz1 : |z1| ≤ 1) (hz2 : |z2| ≤ 1) :
    |totalB strongSD x y z1 - totalB strongSD x y z2| ≤
      10 * |z1 - z2| := by
  have h3 := abs_pow3_sub_le (z1 := z1) (z2 := z2) (R := 1)
    hz1 hz2 (by norm_num)
  have h3' : |z1 ^ 3 - z2 ^ 3| ≤ 3 * |z1 - z2| := by
    calc
      |z1 ^ 3 - z2 ^ 3| ≤ 3 * 1 ^ 2 * |z1 - z2| := h3
      _ = 3 * |z1 - z2| := by ring
  have hdiff : totalB strongSD x y z1 - totalB strongSD x y z2 =
      (z1 - z2) + (1 / 2) * (z1 ^ 3 - z2 ^ 3) := by
    dsimp only [totalB, strongSD]
    unfold strongNpt
    ring
  rw [hdiff]
  have ht := abs_add_le (z1 - z2) ((1 / 2) * (z1 ^ 3 - z2 ^ 3))
  have h2 : |(1 / 2) * (z1 ^ 3 - z2 ^ 3)| ≤ (1 / 2) * (3 * |z1 - z2|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left h3' (by norm_num)
  have hdz : 0 ≤ |z1 - z2| := abs_nonneg _
  calc
    |(z1 - z2) + (1 / 2) * (z1 ^ 3 - z2 ^ 3)|
        ≤ |z1 - z2| + |(1 / 2) * (z1 ^ 3 - z2 ^ 3)| := ht
    _ ≤ |z1 - z2| + (1 / 2) * (3 * |z1 - z2|) :=
      add_le_add (le_refl _) h2
    _ ≤ 10 * |z1 - z2| := by nlinarith

def strongCD : AnnulusStrongOutflowNonlinearData strongSD where
  a0 := 3 / 2
  ha0_pos := by norm_num
  ha0 := by
    intro x hx
    change (3 / 2 : ℝ) ≤ 3 / 2
    exact le_rfl
  L_a := 0
  hL_a := by norm_num
  haLip := by
    intro x hx
    change |(3 / 2 : ℝ) - 3 / 2| ≤ 0 * (exD.b - x)
    norm_num
  u0 := strongU0Fun
  u0Jet := strongU0Jet
  houter := by
    intro x hx y
    exact strong_outer_eq hx y
  hleft_in := by
    intro y
    change strongU0Fun exD.a y = bdyLeftFun strongBoundary y
    rw [bdyLeft_strong]
    have ha : exD.a = 1 := rfl
    rw [ha]
    unfold strongU0Fun
    norm_num
  M_u0 := 1 / 8
  hM_u0 := by norm_num
  hu0_bound := by
    intro x hx y
    have hx0 : 1 ≤ x := hx.1
    have hx1 : x ≤ 2 := hx.2
    unfold strongU0Fun
    rw [mul_one]
    rw [abs_of_nonneg (by linarith : 0 ≤ (x - 1) / 8)]
    linarith
  M_ux := 1 / 8
  hM_ux := by norm_num
  hux_bound := by
    intro x hx y
    unfold strongU0Jet stripJetSep
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    norm_num
  M_uxx := 0
  M_uyy := 0
  hM_uxx := by norm_num
  hM_uyy := by norm_num
  huxx_bound := by
    intro x hx y
    unfold strongU0Jet stripJetSep
    norm_num
  huyy_bound := by
    intro x hx y
    unfold strongU0Jet stripJetSep strongU0Fun
    norm_num
  hR := strongHjump
  hR_y := strongHjump_y
  hR_yy := strongHjump_yy
  hR_def := by
    intro y
    change strongHjump y = bdyRightFun strongBoundary y - strongU0Fun exD.b y
    rw [bdyRight_strong]
    have hb : exD.b = 2 := rfl
    rw [hb]
    unfold strongU0Fun strongHjump
    ring
  hhR_deriv := strongHjump_deriv
  hhR_deriv2 := strongHjump_deriv2
  M_jump := 5 / 64
  M_jump2 := 1 / 64
  hM_jump := by norm_num
  hM_jump2 := by norm_num
  hhR_bound := strongHjump_abs_le
  hhR_yy_bound := strongHjump_yy_abs_le
  R_B := 1
  hR_B := by norm_num
  hRB_u0 := by norm_num
  hRB_jump := by norm_num
  hRB_sum := by norm_num
  L_Bu := 10
  hL_Bu := by norm_num
  hB_lip := by
    intro x hx y z1 z2 hz1 hz2
    exact strong_totalB_lip hz1 hz2

def strongExampleOuter (x _y : ℝ) : ℝ := (x - 1) / 8
def strongExampleSource (x _y : ℝ) : ℝ := 3 / 16 + (x - 1) / 8 + (x - 1) ^ 3 / 1024
def strongExampleComposite (ε x y : ℝ) : ℝ :=
  strongComposite strongSD strongCD ε x y

def balancedExampleSource (x y : ℝ) : ℝ := eval balancedSD.F x y
def balancedExampleComposite (ε x y : ℝ) : ℝ :=
  balancedComposite balancedSD balancedCD ε x y

/-- Closed positive Example 1: balanced nonlinear Bernoulli layers on `q = 2`. -/
theorem annulus_balanced_nonlinear_positive_example :
    ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 < K2 ∧
      ∀ ε : ℝ, ∀ _hε : 0 < ε,
        ∃ uStar : Wq 2 exD,
          ∃ J : StripEllipticJet2D (exAnnulus.toStrip) (modeFunction uStar),
            (∀ x ∈ exD.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
            (∀ x ∈ exD.interior, ∀ y,
              -ε ^ 2 * J.uxx x y - ε ^ 2 * x⁻¹ ^ 2 * J.uyy x y +
                (ε * (3 / 2) - ε ^ 2 / x) * J.ux x y + modeFunction uStar x y +
                ((7 / 20 + 3 / 10 * (x - 1)) * (modeFunction uStar x y) ^ 3 +
                  (3 / 100) * (modeFunction uStar x y) ^ 5) =
                  balancedExampleSource x y) ∧
            (∀ y, modeFunction uStar exD.a y = (1 / 32) * Real.cos y) ∧
            (∀ y, modeFunction uStar exD.b y = (1 / 32) * Real.sin y) ∧
            (∀ (v : ℝ → ℝ → ℝ) (Jv : StripEllipticJet2D (exAnnulus.toStrip) v),
              (∀ x ∈ exD.interior, ∀ y,
                -ε ^ 2 * Jv.uxx x y - ε ^ 2 * x⁻¹ ^ 2 * Jv.uyy x y +
                  (ε * (3 / 2) - ε ^ 2 / x) * Jv.ux x y + v x y +
                  ((7 / 20 + 3 / 10 * (x - 1)) * (v x y) ^ 3 +
                    (3 / 100) * (v x y) ^ 5) = balancedExampleSource x y) →
              (∀ y, v exD.a y = (1 / 32) * Real.cos y) →
              (∀ y, v exD.b y = (1 / 32) * Real.sin y) →
              ∀ x ∈ exD.closed, ∀ y, modeFunction uStar x y = v x y) ∧
            (∀ x ∈ exD.closed, ∀ y,
              |modeFunction uStar x y - balancedExampleComposite ε x y| ≤
                K1 * ε + K2 * ε ^ 2) := by
  obtain ⟨K1, K2, _hK1, _hK2, h1, h2, Hall⟩ :=
    annulus_nonlinear_balanced_allPositive (A := exAnnulus) (q := 2) (by norm_num)
      balancedSD balancedCD
  refine ⟨K1, K2, h1, h2, ?_⟩
  intro ε hε
  obtain ⟨uStar, J, heval, hpde, hleft, hright, huniq, herr⟩ := Hall ε hε
  refine ⟨uStar, J, heval, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y
    simpa only [balancedSD, balNpt, balancedExampleSource, one_mul] using hpde x hx y
  · intro y
    have hl := hleft y
    change modeFunction uStar exD.a y = bdyLeftFun balancedBoundary y at hl
    rw [bdyLeft_balanced] at hl
    exact hl
  · intro y
    have hr := hright y
    change modeFunction uStar exD.b y = bdyRightFun balancedBoundary y at hr
    rw [bdyRight_balanced] at hr
    exact hr
  · intro v Jv hvPDE hvleft hvright x hx y
    apply huniq v Jv
    · intro x' hx' y'
      have hp := hvPDE x' hx' y'
      unfold balancedExampleSource at hp
      dsimp only [balancedSD] at hp ⊢
      unfold balNpt
      simpa only [one_mul] using hp
    · intro y
      change v exD.a y = bdyLeftFun balancedBoundary y
      rw [bdyLeft_balanced]
      exact hvleft y
    · intro y
      change v exD.b y = bdyRightFun balancedBoundary y
      rw [bdyRight_balanced]
      exact hvright y
    · exact hx
  · intro x hx y
    have h := herr x hx y
    simpa only [balancedExampleComposite] using h

/-- Closed positive Example 2: strong outflow nonlinear layer on `q = 2`. -/
theorem annulus_strong_nonlinear_positive_example :
    ∃ K : ℝ, 0 < K ∧
      ∀ ε : ℝ, ∀ _hε : 0 < ε,
        ∃ uStar : Wq 2 exD,
          ∃ J : StripEllipticJet2D (exAnnulus.toStrip) (modeFunction uStar),
            (∀ x ∈ exD.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
            (∀ x ∈ exD.interior, ∀ y,
              -ε * J.uxx x y - ε * x⁻¹ ^ 2 * J.uyy x y + (3 / 2 - ε / x) * J.ux x y +
                modeFunction uStar x y +
                (1 / 2) * (modeFunction uStar x y) ^ 3 =
                  strongExampleSource x y) ∧
            (∀ y, modeFunction uStar exD.a y = 0) ∧
            (∀ y, modeFunction uStar exD.b y = 1 / 16 + (1 / 64) * Real.sin y) ∧
            (∀ (v : ℝ → ℝ → ℝ) (Jv : StripEllipticJet2D (exAnnulus.toStrip) v),
              (∀ x ∈ exD.interior, ∀ y,
                -ε * Jv.uxx x y - ε * x⁻¹ ^ 2 * Jv.uyy x y + (3 / 2 - ε / x) * Jv.ux x y +
                  v x y + (1 / 2) * (v x y) ^ 3 = strongExampleSource x y) →
              (∀ y, v exD.a y = 0) →
              (∀ y, v exD.b y = 1 / 16 + (1 / 64) * Real.sin y) →
              ∀ x ∈ exD.closed, ∀ y, modeFunction uStar x y = v x y) ∧
            (∀ x ∈ exD.closed, ∀ y,
              |modeFunction uStar x y - strongExampleComposite ε x y| ≤ K * ε) := by
  obtain ⟨K, _hK, hKpos, Hall⟩ :=
    annulus_nonlinear_strong_outflow_uniform_error (A := exAnnulus) (q := 2) (by norm_num)
      strongSD strongCD
  refine ⟨K, hKpos, ?_⟩
  intro ε hε
  obtain ⟨uStar, J, heval, hpde, hleft, hright, huniq, herr⟩ := Hall ε hε
  refine ⟨uStar, J, heval, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y
    have hxI : x ∈ exD.closed := Set.Ioo_subset_Icc_self hx
    have hp := hpde x hx y
    dsimp only [strongSD] at hp
    rw [eval_strongFWq hxI y] at hp
    unfold strongFfun strongNpt at hp
    unfold strongExampleSource
    simpa only [one_mul] using hp
  · intro y
    have hl := hleft y
    change modeFunction uStar exD.a y = bdyLeftFun strongBoundary y at hl
    rw [bdyLeft_strong] at hl
    exact hl
  · intro y
    have hr := hright y
    change modeFunction uStar exD.b y = bdyRightFun strongBoundary y at hr
    rw [bdyRight_strong] at hr
    exact hr
  · intro v Jv hvPDE hvleft hvright x hx y
    apply huniq v Jv
    · intro x' hx' y'
      have hx'I : x' ∈ exD.closed := Set.Ioo_subset_Icc_self hx'
      have hp := hvPDE x' hx' y'
      dsimp only [strongSD]
      rw [eval_strongFWq hx'I y']
      unfold strongExampleSource at hp
      unfold strongFfun strongNpt
      simpa only [one_mul] using hp
    · intro y
      change v exD.a y = bdyLeftFun strongBoundary y
      rw [bdyLeft_strong]
      exact hvleft y
    · intro y
      change v exD.b y = bdyRightFun strongBoundary y
      rw [bdyRight_strong]
      exact hvright y
    · exact hx
  · intro x hx y
    have h := herr x hx y
    simpa only [strongExampleComposite] using h

/-! ### Positive Example 3: closed quasilinear outflow barrier -/

def quasiZeroJet : StripEllipticJet2D (exAnnulus.toStrip) (fun _ _ => (0 : ℝ)) :=
  stripJetOfX (S := exAnnulus.toStrip) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x => hasDerivAt_const x (0 : ℝ))

def quasiHfun (y : ℝ) : ℝ := 1 / 16 + (1 / 64) * Real.sin y
def quasiHjump_y (y : ℝ) : ℝ := (1 / 64) * Real.cos y
def quasiHjump_yy (y : ℝ) : ℝ := -(1 / 64) * Real.sin y

lemma quasiH_deriv (y : ℝ) :
    HasDerivAt quasiHfun (quasiHjump_y y) y := by
  have h := (Real.hasDerivAt_sin y).const_mul (1 / 64)
  have h' : HasDerivAt (fun z : ℝ => (1 / 64) * Real.sin z)
      ((1 / 64) * Real.cos y) y := h
  have hfun : quasiHfun = fun z : ℝ => (1 / 16) + (1 / 64) * Real.sin z := by
    funext z; unfold quasiHfun; rfl
  rw [hfun]
  exact h'.const_add (1 / 16 : ℝ)

lemma quasiH_deriv2 (y : ℝ) :
    HasDerivAt quasiHjump_y (quasiHjump_yy y) y := by
  have h := (Real.hasDerivAt_cos y).const_mul (1 / 64)
  have h' : HasDerivAt (fun z : ℝ => (1 / 64) * Real.cos z)
      ((1 / 64) * -Real.sin y) y := h
  have hfun : quasiHjump_y = fun z : ℝ => (1 / 64) * Real.cos z := rfl
  rw [hfun]
  have hder : (1 / 64) * -Real.sin y = quasiHjump_yy y := by
    unfold quasiHjump_yy; ring
  exact h'.congr_deriv hder

lemma quasiH_abs_le (y : ℝ) : |quasiHfun y| ≤ 5 / 64 := by
  have hsin := Real.abs_sin_le_one y
  have h1 : |(1 / 64) * Real.sin y| ≤ 1 / 64 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    nlinarith [abs_nonneg (Real.sin y), hsin]
  have h := abs_add_le (1 / 16 : ℝ) ((1 / 64) * Real.sin y)
  have hpos : |(1 / 16 : ℝ)| = 1 / 16 := by norm_num
  rw [hpos] at h
  unfold quasiHfun
  linarith

lemma quasiH_yy_abs_le (y : ℝ) : |quasiHjump_yy y| ≤ 1 / 64 := by
  have hsin := Real.abs_sin_le_one y
  unfold quasiHjump_yy
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
  nlinarith [abs_nonneg (Real.sin y), hsin]

def quasiData : AnnulusQuasilinearOutflowData exAnnulus where
  a := fun _ => 2
  a0 := 2
  ha0_pos := by norm_num
  ha0 := by
    intro x hx
    exact le_rfl
  L_a := 0
  hL_a := by norm_num
  haLip := by
    intro x hx
    norm_num
  tildeA := fun _ _ z => (1 / 100) * z
  B := fun _ _ z => z
  c0 := 1
  hc0 := by norm_num
  hB_lower := by
    intro x hx y z w hwz
    rw [one_mul]
  L_Bu := 1
  hL_Bu := by norm_num
  R_B := 1
  hR_B := by norm_num
  L_tildeA := 1 / 100
  hL_tildeA := by norm_num
  hAtilde_lip := by
    intro x hx y z w
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
  hAtilde_growth := by
    intro x hx y z
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have hz := abs_nonneg z
    nlinarith
  F := fun _ _ => 0
  G := fun _ => 0
  H := quasiHfun
  u0 := fun _ _ => 0
  u0Jet := quasiZeroJet
  houter := by
    intro x hx y
    change 2 * (0 : ℝ) + 0 = 0
    ring
  hleft_in := by
    intro y
    rfl
  M_u0 := 0
  M_ux := 0
  M_uxx := 0
  M_uyy := 0
  hM_u0 := by norm_num
  hM_ux := by norm_num
  hM_uxx := by norm_num
  hM_uyy := by norm_num
  hu0_bound := by
    intro x hx y
    norm_num
  hux_bound := by
    intro x hx y
    change |(0 : ℝ)| ≤ 0
    norm_num
  huxx_bound := by
    intro x hx y
    change |(0 : ℝ)| ≤ 0
    norm_num
  huyy_bound := by
    intro x hx y
    change |(0 : ℝ)| ≤ 0
    norm_num
  hR := quasiHfun
  hR_y := quasiHjump_y
  hR_yy := quasiHjump_yy
  hR_def := by
    intro y
    ring
  hhR_deriv := quasiH_deriv
  hhR_deriv2 := quasiH_deriv2
  hhR_periodic := by
    intro y
    have h := Real.sin_periodic y
    have := congrArg (fun t : ℝ => (1 / 16) + (1 / 64) * t) h
    simpa only [quasiHfun] using this
  M_jump := 5 / 64
  M_jump2 := 1 / 64
  hM_jump := by norm_num
  hM_jump2 := by norm_num
  hhR_bound := quasiH_abs_le
  hhR_yy_bound := quasiH_yy_abs_le
  hRB_u0 := by norm_num
  hRB_jump := by norm_num
  hRB_sum := by norm_num
  hB_lip := by
    intro x hx y z1 z2 hz1 hz2
    rw [one_mul]
  hmargin := by
    unfold quasiMarginConst quasiM1Const
    norm_num [min_eq_left, min_eq_right]

def quasiExampleM0 : ℝ := quasiM0 quasiData
def quasiExampleM1 : ℝ := quasiM1 quasiData
def quasiExampleComposite (ε x y : ℝ) : ℝ := quasiComposite quasiData ε x y

/-- Closed positive Example 3: quasilinear outflow barrier on the annulus. -/
theorem annulus_quasilinear_barrier_example {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℝ → ℝ → ℝ}
    (hu : AnnulusNonlinearSolution exAnnulus ε
      (fun x y z => quasiData.a x + ε * quasiData.tildeA x y z)
      (fun _ _ _ => 0) quasiData.B quasiData.F quasiData.G quasiData.H u) :
    ∀ x ∈ exD.closed, ∀ y,
      |u x y - quasiExampleComposite ε x y| ≤
        (quasiExampleM0 + quasiExampleM1) * ε := by
  have h := annulus_quasilinear_outflow_barrier_error quasiData hε hε1 hu
  intro x hx y
  have hxy := h x hx y
  simpa [quasiExampleComposite, quasiExampleM0, quasiExampleM1] using hxy


/-! ### Nonzero polar/Cartesian semantic bridge example -/

/-- Nonzero first-coordinate Cartesian profile used in the bridge example. -/
def bridgeU : Plane → ℝ := fun p => p.1

/-- Polar pullback jet for `bridgeU`. -/
def bridgeJet : StripEllipticJet2D exAnnulus.toStrip (polarPullback bridgeU) where
  ux _ θ := Real.cos θ
  uxx _ _ := 0
  uy r θ := -r * Real.sin θ
  uyy r θ := -r * Real.cos θ
  dx r θ _ := by
    have h0 := (hasDerivAt_id' r).mul_const (Real.cos θ)
    have h : HasDerivAt (fun z : ℝ => z * Real.cos θ) (Real.cos θ) r :=
      h0.congr_deriv (by ring)
    convert h using 1
    funext z
    simp [polarPullback, bridgeU, polarMap]
  dxx r θ _ := by
    convert hasDerivAt_const r (Real.cos θ) using 1
  dy r θ _ := by
    have h : HasDerivAt (fun y : ℝ => r * Real.cos y) (r * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul r
    convert h using 1
    · funext y
      simp [polarPullback, bridgeU, polarMap]
    · ring
  dyy r θ _ := by
    have h : HasDerivAt (fun y : ℝ => -r * Real.sin y) (-r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (-r)
    convert h using 1
  left θ := by
    have h0 := (hasDerivAt_id' exAnnulus.toStrip.domX.a).mul_const (Real.cos θ)
    have h : HasDerivAt (fun z : ℝ => z * Real.cos θ) (Real.cos θ)
        exAnnulus.toStrip.domX.a := h0.congr_deriv (by ring)
    convert h.hasDerivWithinAt using 1
    funext z
    simp [polarPullback, bridgeU, polarMap]
  right θ := by
    have h0 := (hasDerivAt_id' exAnnulus.toStrip.domX.b).mul_const (Real.cos θ)
    have h : HasDerivAt (fun z : ℝ => z * Real.cos θ) (Real.cos θ)
        exAnnulus.toStrip.domX.b := h0.congr_deriv (by ring)
    convert h.hasDerivWithinAt using 1
    funext z
    simp [polarPullback, bridgeU, polarMap]
  continuousOn := by
    have hcont : Continuous (fun p : ℝ × ℝ => p.1 * Real.cos p.2) :=
      continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
    simpa [polarPullback, bridgeU, polarMap] using hcont.continuousOn
  periodicY x _ := by
    have hT : exAnnulus.toStrip.periodY = 2 * Real.pi := rfl
    rw [hT]
    intro y
    change x * Real.cos (y + 2 * Real.pi) = x * Real.cos y
    rw [Real.cos_add_two_pi]

/-- Cartesian source with nonzero radial coefficient for the bridge example. -/
def bridgeF (p : Plane) : ℝ := p.1 + Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- Closed nonzero example comparing polar and Cartesian nonlinear residuals. -/
theorem annulus_polar_cartesian_bridge_example {r θ : ℝ}
    (hp : (r, θ) ∈ exAnnulus.toStrip.interior) :
    annulusPolarResidual exAnnulus 1 (fun r _ z => r + z) (fun _ _ _ => 0)
      (fun r _ z => z ^ 2 + r) (fun r θ => bridgeF (polarMap r θ))
      (polarPullback bridgeU) bridgeJet r θ =
    radialNonlinearCartesianResidual 1 (fun r z => r + z)
      (fun r _ z => z ^ 2 + r) bridgeF bridgeU (polarMap r θ) := by
  exact annulus_nonlinear_polar_cartesian_bridge (A := exAnnulus) (ν := 1)
    (by norm_num) (fun r z => r + z) (fun r _ z => z ^ 2 + r) bridgeF
    (u := bridgeU) bridgeJet hp (by unfold bridgeU; fun_prop)
    (by intro ρ z y; rfl)

/-- Explicit nonzero rational value check at the strict interior point `(3/2, 0)`:
both the polar and Cartesian nonlinear residuals equal `15/4`. -/
theorem annulus_polar_cartesian_bridge_value :
    annulusPolarResidual exAnnulus 1 (fun r _ z => r + z) (fun _ _ _ => 0)
      (fun r _ z => z ^ 2 + r) (fun r θ => bridgeF (polarMap r θ))
      (polarPullback bridgeU) bridgeJet (3 / 2) 0 = (15 / 4 : ℝ) ∧
    radialNonlinearCartesianResidual 1 (fun r z => r + z)
      (fun r _ z => z ^ 2 + r) bridgeF bridgeU (polarMap (3 / 2) 0) = (15 / 4 : ℝ) ∧
    (15 / 4 : ℝ) ≠ 0 := by
  have hmem : ((3 / 2 : ℝ), (0 : ℝ)) ∈ exAnnulus.toStrip.interior := by
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · change (1 : ℝ) < 3 / 2
      norm_num
    · change (3 / 2 : ℝ) < 2
      norm_num
  have hbridge := annulus_polar_cartesian_bridge_example (r := 3 / 2) (θ := 0) hmem
  have hF : bridgeF (polarMap (3 / 2) 0) = 3 := by
    unfold bridgeF polarMap
    have hsq : Real.sqrt (((3 / 2 : ℝ) * Real.cos 0) ^ 2 +
        ((3 / 2 : ℝ) * Real.sin 0) ^ 2) = 3 / 2 := by
      rw [show ((3 / 2 : ℝ) * Real.cos 0) ^ 2 + ((3 / 2 : ℝ) * Real.sin 0) ^ 2 =
          (3 / 2) ^ 2 by norm_num [Real.cos_zero, Real.sin_zero]]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq]
    norm_num
  have hpolar : annulusPolarResidual exAnnulus 1 (fun r _ z => r + z) (fun _ _ _ => 0)
      (fun r _ z => z ^ 2 + r) (fun r θ => bridgeF (polarMap r θ))
      (polarPullback bridgeU) bridgeJet (3 / 2) 0 = (15 / 4 : ℝ) := by
    have huxx : bridgeJet.uxx (3 / 2) 0 = 0 := by
      unfold bridgeJet
      norm_num
    have huyy : bridgeJet.uyy (3 / 2) 0 = -(3 / 2) := by
      unfold bridgeJet
      norm_num [Real.cos_zero]
    have hux : bridgeJet.ux (3 / 2) 0 = 1 := by
      unfold bridgeJet
      norm_num [Real.cos_zero]
    have hval : polarPullback bridgeU (3 / 2) 0 = (3 / 2 : ℝ) := by
      unfold polarPullback bridgeU polarMap
      norm_num [Real.cos_zero, Real.sin_zero]
    unfold annulusPolarResidual
    dsimp only
    rw [huxx, huyy, hux, hval, hF]
    norm_num
  refine ⟨hpolar, ?_, by norm_num⟩
  rw [← hbridge]
  exact hpolar

/-! ### Hard negative tests -/

/-- Residual of the balanced example operator with cubic reaction. -/
def cubicBalancedResidual (ε : ℝ) (v : ℝ → ℝ → ℝ)
    (J : StripEllipticJet2D exAnnulus.toStrip v) (x y : ℝ) : ℝ :=
  semilinearResidual (ν₁ := ε ^ 2) (ν₂ := ε ^ 2)
    (fun _ _ => ε * (3 / 2)) (fun _ _ => 0)
    (fun _ _ z => z + z ^ 3) (fun _ _ => 0) v J x y

/-- The shifted linearized exponential layer jet for the cubic balanced operator. -/
def linearLayerJet (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D exAnnulus.toStrip
      (fun x _ => Real.exp (-((x - 1) / (2 * ε)))) := by
  refine stripJetOfX (fun x => Real.exp (-((x - 1) / (2 * ε))))
    (fun x => -(1 / (2 * ε)) * Real.exp (-((x - 1) / (2 * ε))))
    (fun x => (1 / (4 * ε ^ 2)) * Real.exp (-((x - 1) / (2 * ε)))) ?_ ?_
  · intro x
    have h := ((((hasDerivAt_id x).sub_const 1).div_const (2 * ε)).neg.exp)
    have h' : HasDerivAt (fun z => Real.exp (-((z - 1) / (2 * ε))))
        (Real.exp (-((x - 1) / (2 * ε))) * (-(1 / (2 * ε)))) x := by
      simpa only [Pi.neg_apply, id_eq] using h
    have hder : Real.exp (-((x - 1) / (2 * ε))) * (-(1 / (2 * ε))) =
        -(1 / (2 * ε)) * Real.exp (-((x - 1) / (2 * ε))) := by ring
    exact h'.congr_deriv hder
  · intro x
    have h := (((((hasDerivAt_id x).sub_const 1).div_const (2 * ε)).neg.exp).const_mul
      (-(1 / (2 * ε))))
    have h' : HasDerivAt
        (fun z => -(1 / (2 * ε)) * Real.exp (-((z - 1) / (2 * ε))))
        (-(1 / (2 * ε)) * (Real.exp (-((x - 1) / (2 * ε))) * (-(1 / (2 * ε))))) x := by
      simpa only [Pi.neg_apply, id_eq] using h
    have hder : -(1 / (2 * ε)) *
        (Real.exp (-((x - 1) / (2 * ε))) * (-(1 / (2 * ε)))) =
        (1 / (4 * ε ^ 2)) * Real.exp (-((x - 1) / (2 * ε))) := by
      field_simp [hε.ne']; ring
    exact h'.congr_deriv hder

lemma linearLayerJet_ux (ε : ℝ) (hε : 0 < ε) (x y : ℝ) :
    (linearLayerJet ε hε).ux x y =
      -(1 / (2 * ε)) * Real.exp (-((x - 1) / (2 * ε))) := rfl

lemma linearLayerJet_uxx (ε : ℝ) (hε : 0 < ε) (x y : ℝ) :
    (linearLayerJet ε hε).uxx x y =
      (1 / (4 * ε ^ 2)) * Real.exp (-((x - 1) / (2 * ε))) := rfl

lemma linearLayerJet_uyy (ε : ℝ) (hε : 0 < ε) (x y : ℝ) :
    (linearLayerJet ε hε).uyy x y = 0 := rfl

lemma linearized_layer_values {ε : ℝ} (hε : 0 < ε) :
    (linearLayerJet ε hε).ux (1 + ε) 0 = -(1 / (2 * ε)) * Real.exp (-(1 / 2 : ℝ)) ∧
    (linearLayerJet ε hε).uxx (1 + ε) 0 =
      (1 / (4 * ε ^ 2)) * Real.exp (-(1 / 2 : ℝ)) ∧
    (linearLayerJet ε hε).uyy (1 + ε) 0 = 0 := by
  have harg : -(((1 + ε) - 1) / (2 * ε)) = -(1 / 2 : ℝ) := by
    have h1 : ((1 + ε) - 1) = ε := by ring
    have h2 : (2 : ℝ) * ε ≠ 0 := by positivity
    rw [h1]
    field_simp [h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [linearLayerJet_ux, harg]
  · rw [linearLayerJet_uxx, harg]
  · rw [linearLayerJet_uyy]

theorem linearized_residual_at {ε : ℝ} (hε : 0 < ε) :
    cubicBalancedResidual ε (fun x _ => Real.exp (-((x - 1) / (2 * ε))))
      (linearLayerJet ε hε) (1 + ε) 0 =
      Real.exp (-(3 / 2 : ℝ)) +
        Real.exp (-(1 / 2 : ℝ)) * (ε / (2 * (1 + ε))) := by
  obtain ⟨hux, huxx, huyy⟩ := linearized_layer_values hε
  unfold cubicBalancedResidual semilinearResidual
  dsimp only
  rw [hux, huxx, huyy]
  have hv : Real.exp (-(((1 + ε) - 1) / (2 * ε))) = Real.exp (-(1 / 2 : ℝ)) := by
    have h1 : ((1 + ε) - 1) = ε := by ring
    have h2 : (2 : ℝ) * ε ≠ 0 := by positivity
    congr 1
    rw [h1]
    field_simp [h2]
  have hE3 : Real.exp (-(1 / 2 : ℝ)) ^ 3 = Real.exp (-(3 / 2 : ℝ)) := by
    calc
      Real.exp (-(1 / 2 : ℝ)) ^ 3 = Real.exp (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by ring
      _ = Real.exp ((-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ))) *
          Real.exp (-(1 / 2 : ℝ)) := by rw [← Real.exp_add]
      _ = Real.exp ((-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ))) := by
        rw [← Real.exp_add]
      _ = Real.exp (-(3 / 2 : ℝ)) := by norm_num
  rw [hv, hE3]
  have hI : (1 + ε) ≠ 0 := by positivity
  field_simp [hε.ne', hI]
  ring

/-- Negative Test 1: the linearized layer fails the nonlinear balanced
equation at the strict interior point `(1 + ε, 0)`; no `O(ε)` residual bound
exists. -/
theorem annulus_linearized_layer_fails_nonlinear_balanced :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      |cubicBalancedResidual ε (fun x _ => Real.exp (-((x - 1) / (2 * ε))))
        (linearLayerJet ε hε.1) (1 + ε) 0| ≤ C * ε := by
  rintro ⟨C, hC, hbound⟩
  let ε : ℝ := min (1 / 4)
    (Real.exp (-(3 / 2 : ℝ)) / (2 * (C + 1)))
  have hδpos : 0 < Real.exp (-(3 / 2 : ℝ)) := Real.exp_pos _
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hδpos (by positivity))
  have hεlt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεmem : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hεpos, hεlt⟩
  have hres := linearized_residual_at (ε := ε) hεpos
  have hb := hbound ε hεmem
  have hnonneg : 0 ≤ Real.exp (-(1 / 2 : ℝ)) * (ε / (2 * (1 + ε))) := by positivity
  have hlow : Real.exp (-(3 / 2 : ℝ)) ≤
      |cubicBalancedResidual ε (fun x _ => Real.exp (-((x - 1) / (2 * ε))))
        (linearLayerJet ε hεpos) (1 + ε) 0| := by
    rw [hres]
    have hsum : 0 ≤ Real.exp (-(3 / 2 : ℝ)) +
        Real.exp (-(1 / 2 : ℝ)) * (ε / (2 * (1 + ε))) := by linarith
    rw [abs_of_nonneg hsum]
    linarith
  have hle : ε ≤ Real.exp (-(3 / 2 : ℝ)) / (2 * (C + 1)) := min_le_right _ _
  have hCε : C * ε ≤ C * (Real.exp (-(3 / 2 : ℝ)) / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hle hC.le
  have hCε' : C * (Real.exp (-(3 / 2 : ℝ)) / (2 * (C + 1))) <
      Real.exp (-(3 / 2 : ℝ)) := by
    have hden : 0 < 2 * (C + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [hC, hδpos]
  linarith

/-- Negative Test 2: curvature obstruction.  The outer profile of the strong
example satisfies the flat outer equation, but its full polar residual carries
the curvature leak `-ε/(8r)`; at the strict interior point `r = 1 + ε` its
absolute value is exactly `ε/(8(1+ε)) ≥ ε/12`, so no `O(ε²)` residual bound
exists when the polar curvature term is ignored. -/
lemma annulus_curvature_outer_residual {ε : ℝ} (hε : 0 < ε) :
    annulusPolarResidual exAnnulus ε (fun _ _ _ => (3 / 2 : ℝ))
      (fun _ _ _ => 0) (fun _ _ z => z + (1 / 2) * z ^ 3)
      (fun x _ => strongFfun x) strongU0Fun strongU0Jet (1 + ε) 0 =
      -ε / (8 * (1 + ε)) := by
  unfold annulusPolarResidual strongU0Fun strongU0Jet stripJetSep strongFfun
  have hI : (1 + ε) ≠ 0 := by positivity
  field_simp [hI]
  ring

theorem annulus_curvature_nonlinear_obstruction :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, ∀ _hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        |annulusPolarResidual exAnnulus ε (fun _ _ _ => (3 / 2 : ℝ))
          (fun _ _ _ => 0) (fun _ _ z => z + (1 / 2) * z ^ 3)
          (fun x _ => strongFfun x) strongU0Fun strongU0Jet (1 + ε) 0| ≤
            C * ε ^ 2 := by
  rintro ⟨C, hC, hbound⟩
  let ε : ℝ := min (1 / 4) (1 / (16 * (C + 1)))
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεlt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεmem : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hεpos, hεlt⟩
  have hres := annulus_curvature_outer_residual (ε := ε) hεpos
  have hb := hbound ε hεmem
  have hdenpos : 0 < 8 * (1 + ε) := by positivity
  rw [hres, show -ε / (8 * (1 + ε)) = -(ε / (8 * (1 + ε))) by ring,
    abs_neg, abs_of_pos (by positivity : 0 < ε / (8 * (1 + ε)))] at hb
  have hfrac : ε / 12 ≤ ε / (8 * (1 + ε)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) hdenpos]
    nlinarith [hεpos, hεlt]
  have hle : ε / 12 ≤ C * ε ^ 2 := le_trans hfrac hb
  have hle' : (1 / 12 : ℝ) * ε ≤ (C * ε) * ε := by
    have e1 : (1 / 12 : ℝ) * ε = ε / 12 := by ring
    have e2 : (C * ε) * ε = C * ε ^ 2 := by ring
    rw [e1, e2]
    exact hle
  have hdiv : (1 : ℝ) / 12 ≤ C * ε :=
    (mul_le_mul_iff_of_pos_right hεpos).mp hle'
  have hleC : ε ≤ 1 / (16 * (C + 1)) := min_le_right _ _
  have hCε : C * ε ≤ C * (1 / (16 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hleC hC.le
  have hCε' : C * (1 / (16 * (C + 1))) < 1 / 16 := by
    have hden : 0 < 16 * (C + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith [hC]
  linarith

/-- Negative Test 3: a wrong outer approximation fails uniformly against the
same strong-advection nonlinear solutions. -/
lemma strongComposite_mid_abs_le {ε : ℝ} (hε : 0 < ε) :
    |strongExampleComposite ε (3 / 2) 0| ≤ 1 / 16 := by
  have h1 : strongCD.u0 (3 / 2) 0 = 1 / 16 := by
    change strongU0Fun (3 / 2) 0 = 1 / 16
    unfold strongU0Fun
    norm_num
  have h2 : strongCD.hR 0 = -1 / 16 := by
    change strongHjump 0 = -1 / 16
    unfold strongHjump
    norm_num
  have h3 : strongSD.drift exAnnulus.r2 = 3 / 2 := rfl
  have hE0 : 0 < Real.exp (-(3 / 2) * (exAnnulus.r2 - 3 / 2) / ε) := Real.exp_pos _
  have hE1 : Real.exp (-(3 / 2) * (exAnnulus.r2 - 3 / 2) / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hr : exAnnulus.r2 = 2 := rfl
    rw [hr]
    have hpos : 0 < (3 / 2) * (2 - 3 / 2) / ε := by positivity
    have heq : -(3 / 2) * (2 - 3 / 2) / ε = -((3 / 2) * (2 - 3 / 2) / ε) := by ring
    rw [heq]
    linarith
  have hval : strongExampleComposite ε (3 / 2) 0 =
      1 / 16 + (-1 / 16) * Real.exp (-(3 / 2) * (exAnnulus.r2 - 3 / 2) / ε) := by
    unfold strongExampleComposite strongComposite
    rw [h1, h2, h3]
  rw [hval]
  have hnon : 0 ≤ 1 / 16 + (-1 / 16) *
      Real.exp (-(3 / 2) * (exAnnulus.r2 - 3 / 2) / ε) := by nlinarith
  rw [abs_of_nonneg hnon]
  nlinarith

theorem annulus_wrong_outer_fails_strong_nonlinear :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (uStar : Wq 2 exD)
        (J : StripEllipticJet2D (exAnnulus.toStrip) (modeFunction uStar)),
        (∀ x ∈ exD.interior, ∀ y,
          -ε * J.uxx x y - ε * x⁻¹ ^ 2 * J.uyy x y + (3 / 2 - ε / x) * J.ux x y +
            modeFunction uStar x y +
            (1 / 2) * (modeFunction uStar x y) ^ 3 =
              strongExampleSource x y) →
        |modeFunction uStar (3 / 2) 0 - (-1 : ℝ)| ≤ C * ε := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨K, hKpos, Hall⟩ := annulus_strong_nonlinear_positive_example
  let ε : ℝ := min (1 / 2) (min (1 / (4 * (K + 1))) (1 / (2 * (C + 1))))
  have hεpos : 0 < ε := by
    apply lt_min (by norm_num)
    apply lt_min (by positivity) (by positivity)
  have hεlt1 : ε < 1 := by
    have hle : ε ≤ 1 / 2 := min_le_left _ _
    linarith
  have hεmem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hεpos, hεlt1⟩
  obtain ⟨uStar, J, _heval, hpde, _hleft, _hright, _huniq, herr⟩ :=
    Hall ε hεpos
  have hwrong := hbound ε hεmem uStar J hpde
  have hVerr : |modeFunction uStar (3 / 2) 0 - strongExampleComposite ε (3 / 2) 0| ≤
      K * ε := by
    have hx : (3 / 2 : ℝ) ∈ exD.closed := by
      refine ⟨?_, ?_⟩
      · change (1 : ℝ) ≤ 3 / 2
        norm_num
      · change (3 / 2 : ℝ) ≤ 2
        norm_num
    exact herr (3 / 2) hx 0
  have hVabs : |strongExampleComposite ε (3 / 2) 0| ≤ 1 / 16 :=
    strongComposite_mid_abs_le hεpos
  have huabs : |modeFunction uStar (3 / 2) 0| ≤ K * ε + 1 / 16 := by
    have htri := abs_add_le (modeFunction uStar (3 / 2) 0 - strongExampleComposite ε (3 / 2) 0)
      (strongExampleComposite ε (3 / 2) 0)
    have heq : (modeFunction uStar (3 / 2) 0 - strongExampleComposite ε (3 / 2) 0) +
        strongExampleComposite ε (3 / 2) 0 = modeFunction uStar (3 / 2) 0 := by ring
    rw [heq] at htri
    linarith
  have hKle : ε ≤ 1 / (4 * (K + 1)) := by
    have h1 : ε ≤ min (1 / (4 * (K + 1))) (1 / (2 * (C + 1))) := min_le_right _ _
    exact le_trans h1 (min_le_left _ _)
  have hKε : K * ε < 1 / 4 := by
    have hden : 0 < 4 * (K + 1) := by positivity
    have hm := mul_le_mul_of_nonneg_left hKle hKpos.le
    have hfrac : K * (1 / (4 * (K + 1))) < 1 / 4 := by
      rw [mul_one_div, div_lt_iff₀ hden]
      nlinarith [hKpos]
    exact lt_of_le_of_lt hm hfrac
  have hCle : ε ≤ 1 / (2 * (C + 1)) := by
    have h1 : ε ≤ min (1 / (4 * (K + 1))) (1 / (2 * (C + 1))) := min_le_right _ _
    exact le_trans h1 (min_le_right _ _)
  have hCε : C * ε < 1 / 2 := by
    have hden : 0 < 2 * (C + 1) := by positivity
    have hm := mul_le_mul_of_nonneg_left hCle hC.le
    have hfrac : C * (1 / (2 * (C + 1))) < 1 / 2 := by
      rw [mul_one_div, div_lt_iff₀ hden]
      nlinarith [hC]
    exact lt_of_le_of_lt hm hfrac
  have hlow : |modeFunction uStar (3 / 2) 0 - (-1 : ℝ)| ≥
      1 - |modeFunction uStar (3 / 2) 0| := by
    let a : ℝ := modeFunction uStar (3 / 2) 0
    have h := abs_add_le (a + 1) (-a)
    have hsum : (a + 1) + (-a) = 1 := by ring
    have h1 : (1 : ℝ) ≤ |a + 1| + |a| := by
      rw [hsum] at h
      simpa only [abs_one, abs_neg] using h
    have h2 : |a + 1| = |a - (-1 : ℝ)| := by
      congr 1
      ring
    rw [h2] at h1
    linarith
  linarith

/-- Non-monotone reaction used in Negative Test 4. -/
def nonmonotoneB (x _y z : ℝ) : ℝ :=
  -(Real.pi ^ 2) * z + z ^ 3 - (Real.sin (Real.pi * (x - 1))) ^ 2 * z

/-- The shifted sine profile jet on the annulus. -/
def sinProfileJet : StripEllipticJet2D exAnnulus.toStrip
    (fun x _ => Real.sin (Real.pi * (x - 1))) := by
  refine stripJetOfX (fun x => Real.sin (Real.pi * (x - 1)))
    (fun x => Real.pi * Real.cos (Real.pi * (x - 1)))
    (fun x => -(Real.pi ^ 2) * Real.sin (Real.pi * (x - 1))) ?_ ?_
  · intro x
    have hbase : HasDerivAt (fun y : ℝ => Real.pi * (y - 1)) Real.pi x := by
      have h := ((hasDerivAt_id' x).sub_const 1).const_mul Real.pi
      have h' : HasDerivAt (fun y : ℝ => Real.pi * (y - 1)) (Real.pi * 1) x := h
      convert h' using 1
      ring
    have h' := hbase.sin
    convert h' using 1
    ring
  · intro x
    have hbase : HasDerivAt (fun y : ℝ => Real.pi * (y - 1)) Real.pi x := by
      have h := ((hasDerivAt_id' x).sub_const 1).const_mul Real.pi
      have h' : HasDerivAt (fun y : ℝ => Real.pi * (y - 1)) (Real.pi * 1) x := h
      convert h' using 1
      ring
    have h' := hbase.cos.const_mul Real.pi
    convert h' using 1
    ring

/-- Negative Test 4: without monotonicity, two distinct classical solutions
exist for the same zero-data genuinely elliptic problem `ν = 1`, with radial
drift `1/r` cancelling the polar curvature term, on the annulus. -/
theorem annulus_nonmonotone_nonuniqueness :
    (∃ u1 u2 : ℝ → ℝ → ℝ,
      Nonempty (AnnulusNonlinearSolution exAnnulus 1 (fun r _ _ => 1 / r)
          (fun _ _ _ => 0) nonmonotoneB (fun _ _ => 0) (fun _ => 0) (fun _ => 0) u1) ∧
      Nonempty (AnnulusNonlinearSolution exAnnulus 1 (fun r _ _ => 1 / r)
          (fun _ _ _ => 0) nonmonotoneB (fun _ _ => 0) (fun _ => 0) (fun _ => 0) u2) ∧
      u1 (3 / 2) 0 ≠ u2 (3 / 2) 0) ∧
    ¬ (∀ x ∈ exAnnulus.toStrip.domX.interior, ∀ y, StrictMono (nonmonotoneB x y)) := by
  let zeroJet : StripEllipticJet2D exAnnulus.toStrip (fun _ _ => (0 : ℝ)) :=
    stripJetOfX (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => hasDerivAt_const x (0 : ℝ))
      (fun x => hasDerivAt_const x (0 : ℝ))
  have hsol1 : AnnulusNonlinearSolution exAnnulus 1 (fun r _ _ => 1 / r)
      (fun _ _ _ => 0) nonmonotoneB (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ => 0) :=
    { jet := zeroJet
      residual := by
        intro x hx y
        unfold annulusPolarResidual
        simp [zeroJet, stripJetOfX, nonmonotoneB]
      left := by intro y; rfl
      right := by intro y; rfl }
  have hsol2 : AnnulusNonlinearSolution exAnnulus 1 (fun r _ _ => 1 / r)
      (fun _ _ _ => 0) nonmonotoneB (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x _ => Real.sin (Real.pi * (x - 1))) :=
    { jet := sinProfileJet
      residual := by
        intro x hx y
        unfold annulusPolarResidual
        simp only [sinProfileJet, stripJetOfX, nonmonotoneB]
        ring
      left := by
        intro y
        have hr1 : exAnnulus.r1 = 1 := rfl
        rw [hr1]
        norm_num
      right := by
        intro y
        have hr2 : exAnnulus.r2 = 2 := rfl
        rw [hr2]
        norm_num [Real.sin_pi] }
  constructor
  · refine ⟨fun _ _ => 0, fun x _ => Real.sin (Real.pi * (x - 1)), ?_⟩
    refine ⟨⟨hsol1⟩, ⟨hsol2⟩, ?_⟩
    change (0 : ℝ) ≠ Real.sin (Real.pi * (3 / 2 - 1))
    have harg : Real.pi * (3 / 2 - 1) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  · intro h
    have hx : (3 / 2 : ℝ) ∈ exAnnulus.toStrip.domX.interior := by
      refine ⟨?_, ?_⟩
      · change (1 : ℝ) < 3 / 2
        norm_num
      · change (3 / 2 : ℝ) < 2
        norm_num
    have hmono := h (3 / 2) hx 0
    have hlt := hmono (show (0 : ℝ) < 1 by norm_num)
    have hB0 : nonmonotoneB (3 / 2) 0 0 = 0 := by simp [nonmonotoneB]
    have harg : Real.pi * ((3 / 2 : ℝ) - 1) = Real.pi / 2 := by ring
    have hsin : (Real.sin (Real.pi * ((3 / 2 : ℝ) - 1))) ^ 2 = 1 := by
      rw [harg, Real.sin_pi_div_two]; norm_num
    have hB1 : nonmonotoneB (3 / 2) 0 1 = -(Real.pi ^ 2) := by
      unfold nonmonotoneB
      rw [hsin]
      ring
    rw [hB0, hB1] at hlt
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    linarith

/-- Explicit rejection of the monotonicity premise in Negative Test 4. -/
theorem annulus_nonmonotone_premise_rejected :
    ¬ (∀ x ∈ exAnnulus.toStrip.domX.interior, ∀ y, StrictMono (nonmonotoneB x y)) := by
  intro h
  have hx : (3 / 2 : ℝ) ∈ exAnnulus.toStrip.domX.interior := by
    refine ⟨?_, ?_⟩
    · change (1 : ℝ) < 3 / 2
      norm_num
    · change (3 / 2 : ℝ) < 2
      norm_num
  have hmono := h (3 / 2) hx 0
  have hlt := hmono (show (0 : ℝ) < 1 by norm_num)
  have hB0 : nonmonotoneB (3 / 2) 0 0 = 0 := by simp [nonmonotoneB]
  have harg : Real.pi * ((3 / 2 : ℝ) - 1) = Real.pi / 2 := by ring
  have hsin : (Real.sin (Real.pi * ((3 / 2 : ℝ) - 1))) ^ 2 = 1 := by
    rw [harg, Real.sin_pi_div_two]; norm_num
  have hB1 : nonmonotoneB (3 / 2) 0 1 = -(Real.pi ^ 2) := by
    unfold nonmonotoneB
    rw [hsin]
    ring
  rw [hB0, hB1] at hlt
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  linarith

/-- Shifted exponential barrier jet used in the quasilinear margin negative test. -/
def barrierJet (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D exAnnulus.toStrip
      (fun x _ => Real.exp (-((x - 1) / ε))) := by
  refine stripJetOfX (fun x => Real.exp (-((x - 1) / ε)))
    (fun x => -(1 / ε) * Real.exp (-((x - 1) / ε)))
    (fun x => (1 / ε ^ 2) * Real.exp (-((x - 1) / ε))) ?_ ?_
  · intro x
    have h := ((((hasDerivAt_id x).sub_const 1).div_const ε).neg.exp)
    have h' : HasDerivAt (fun z => Real.exp (-((z - 1) / ε)))
        (Real.exp (-((x - 1) / ε)) * (-(1 / ε))) x := by
      simpa only [Pi.neg_apply, id_eq] using h
    have hder : Real.exp (-((x - 1) / ε)) * (-(1 / ε)) =
        -(1 / ε) * Real.exp (-((x - 1) / ε)) := by ring
    exact h'.congr_deriv hder
  · intro x
    have h := (((((hasDerivAt_id x).sub_const 1).div_const ε).neg.exp).const_mul
      (-(1 / ε)))
    have h' : HasDerivAt
        (fun z => -(1 / ε) * Real.exp (-((z - 1) / ε)))
        (-(1 / ε) * (Real.exp (-((x - 1) / ε)) * (-(1 / ε)))) x := by
      simpa only [Pi.neg_apply, id_eq] using h
    have hder : -(1 / ε) * (Real.exp (-((x - 1) / ε)) * (-(1 / ε))) =
        (1 / ε ^ 2) * Real.exp (-((x - 1) / ε)) := by
      field_simp [hε.ne']
    exact h'.congr_deriv hder

theorem barrierJet_ux (ε : ℝ) (hε : 0 < ε) (x y : ℝ) :
    (barrierJet ε hε).ux x y = -(1 / ε) * Real.exp (-((x - 1) / ε)) := rfl

theorem annulus_quasilinear_margin_violation_rejected :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ∀ hε : ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ¬ (∀ x ∈ exAnnulus.toStrip.domX.interior, ∀ y, ∀ z w : ℝ, w < z →
        z - w > |z - w| * |(barrierJet ε hε.1).ux x y|) := by
  refine ⟨Real.exp (-1) / 2, by positivity, ?_⟩
  intro ε hε hmargin
  have hεpos : 0 < ε := hε.1
  have hεlt : ε < Real.exp (-1) / 2 := hε.2
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hεlt1 : ε < 1 := by linarith [Real.exp_pos (-1)]
  have hx : (1 + ε) ∈ exAnnulus.toStrip.domX.interior := by
    refine ⟨?_, ?_⟩
    · have ha : exAnnulus.toStrip.domX.a = 1 := rfl
      rw [ha]
      linarith
    · have hb : exAnnulus.toStrip.domX.b = 2 := rfl
      rw [hb]
      linarith
  have hm := hmargin (1 + ε) hx 0 1 0 zero_lt_one
  have hux : (barrierJet ε hεpos).ux (1 + ε) 0 = -(1 / ε) * Real.exp (-1) := by
    rw [barrierJet_ux]
    have harg : -(((1 + ε) - 1) / ε) = -1 := by
      field_simp [hεpos.ne']
      ring
    rw [harg]
  rw [hux] at hm
  have huxabs : |-(1 / ε) * Real.exp (-1)| = Real.exp (-1) / ε := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (1 / ε : ℝ)),
      abs_of_pos (Real.exp_pos _)]
    field_simp [hεpos.ne']
  rw [huxabs] at hm
  norm_num at hm
  have hgt : Real.exp (-1) / ε > 2 := by
    rw [gt_iff_lt, lt_div_iff₀ hεpos]
    linarith [hεlt]
  linarith

end

end NonlinearAnnulusAsymptoticsExample
