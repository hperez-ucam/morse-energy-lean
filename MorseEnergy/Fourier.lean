import Mathlib

/-!
# `exp (-a‖x‖)` on `ℝ³` as an integral of cosines

Main identity: `∫ cos⟪x,k⟫ / (a² + ‖k‖²)² dk = (π²/a) · exp (-a‖x‖)` on `ℝ³`.
-/

open Real MeasureTheory Set

namespace Morse

/-- Physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Cauchy–Schlömilch integral, case `B > 0`. -/
lemma glasser_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ s in Ioi (0:ℝ), rexp (-(A * s - B / s) ^ 2) = √π / (2 * A) := by
  set f : ℝ → ℝ := fun s => A * s - B / s with hf
  set G : ℝ → ℝ := fun s => rexp (-(A * s - B / s) ^ 2) with hG
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivWithinAt f (A + B / s ^ 2) (Ioi 0) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have h1 : HasDerivAt f (A * 1 - (0 * s - B * 1) / s ^ 2) s :=
      ((hasDerivAt_id s).const_mul A).sub ((hasDerivAt_const s B).div (hasDerivAt_id s) hs0)
    convert h1.hasDerivWithinAt using 1
    ring
  have hmono : StrictMonoOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0:ℝ) < x := hx
    have hy' : (0:ℝ) < y := hy
    have h1 : B / y < B / x := div_lt_div_of_pos_left hB hx' hxy
    have h2 : A * x < A * y := mul_lt_mul_of_pos_left hxy hA
    simp only [hf]; linarith
  have himg : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hD : 0 < y ^ 2 + 4 * A * B := by positivity
    have hsq := Real.sq_sqrt hD.le
    have hroot : 0 < y + √(y ^ 2 + 4 * A * B) := by
      have : |y| < √(y ^ 2 + 4 * A * B) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hA hB])
      linarith [neg_abs_le y]
    obtain ⟨u, hu⟩ : ∃ u, u = y + √(y ^ 2 + 4 * A * B) := ⟨_, rfl⟩
    have hu0 : 0 < u := hu ▸ hroot
    have hu2 : u ^ 2 - 2 * y * u = 4 * A * B := by
      have : √(y ^ 2 + 4 * A * B) = u - y := by rw [hu]; ring
      rw [this] at hsq; linarith
    refine ⟨u / (2 * A), by simp only [mem_Ioi]; positivity, ?_⟩
    have e : A * (u / (2 * A)) - B / (u / (2 * A)) = (u ^ 2 - 4 * A * B) / (2 * u) := by
      field_simp; ring
    simp only [hf]
    rw [e, ← hu2, div_eq_iff (by positivity)]
    ring
  have hab : ∀ s ∈ Ioi (0:ℝ), |A + B / s ^ 2| = A + B / s ^ 2 := fun s _ => abs_of_pos (by positivity)
  have hgi : Integrable (fun y : ℝ => rexp (-y ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hint0 : IntegrableOn (fun s => |A + B / s ^ 2| • rexp (-(f s) ^ 2)) (Ioi 0) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hmono.injOn
      (fun y => rexp (-y ^ 2)), himg]
    exact hgi.integrableOn
  have hint1 : IntegrableOn (fun s => (A + B / s ^ 2) * G s) (Ioi 0) :=
    hint0.congr_fun (fun s hs => by simp only [hab s hs, smul_eq_mul, hG, hf]) measurableSet_Ioi
  have hcont : ContinuousOn G (Ioi 0) := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have : ContinuousAt G s := by simp only [hG]; fun_prop (disch := exact hs0)
    exact this.continuousWithinAt
  have hGi : IntegrableOn G (Ioi 0) := by
    refine Integrable.mono' (hint1.const_mul A⁻¹) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : (0:ℝ) < s := hs
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc]
    refine le_mul_of_one_le_left (exp_pos _).le ?_
    rw [inv_mul_eq_div, le_div_iff₀ hA, one_mul]
    linarith [show 0 ≤ B / s ^ 2 by positivity]
  have htot : ∫ s in Ioi (0:ℝ), (A + B / s ^ 2) * G s = √π := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hmono.injOn
      (fun y => rexp (-y ^ 2))
    rw [himg, Measure.restrict_univ] at h
    have h2 : ∫ y : ℝ, rexp (-y ^ 2) = √π := by simpa using integral_gaussian 1
    rw [h2] at h
    rw [h]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun s hs => by simp only [hab s hs, smul_eq_mul, hG, hf])
  -- the other half, with `s ↦ B / (A s)`
  have hinv : ∫ s in Ioi (0:ℝ), (B / s ^ 2) * G s = A * ∫ s in Ioi (0:ℝ), G s := by
    have hd' : ∀ s ∈ Ioi (0:ℝ), HasDerivWithinAt (fun s : ℝ => B / A / s) (-(B / A) / s ^ 2) (Ioi 0) s := by
      intro s hs
      have hs0 : s ≠ 0 := ne_of_gt hs
      have h1 : HasDerivAt (fun s : ℝ => B / A / s) ((0 * s - B / A * 1) / s ^ 2) s :=
        (hasDerivAt_const s (B / A)).div (hasDerivAt_id s) hs0
      convert h1.hasDerivWithinAt using 1
      ring
    have hinj : InjOn (fun s : ℝ => B / A / s) (Ioi 0) := by
      intro x hx y hy hxy
      have hx' : x ≠ 0 := ne_of_gt hx
      have hy' : y ≠ 0 := ne_of_gt hy
      have hBA : B / A ≠ 0 := by positivity
      have h2 : B / A / x = B / A / y := hxy
      rw [div_eq_div_iff hx' hy'] at h2
      exact (mul_left_cancel₀ hBA h2).symm
    have him : (fun s : ℝ => B / A / s) '' Ioi 0 = Ioi 0 := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        have : (0:ℝ) < s := hs
        simp only [mem_Ioi]; positivity
      · intro hy
        have : (0:ℝ) < y := hy
        exact ⟨B / A / y, by simp only [mem_Ioi]; positivity, by field_simp⟩
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd' hinj G
    rw [him] at h
    rw [h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0:ℝ) < s := hs
    have e1 : |-(B / A) / s ^ 2| = B / A / s ^ 2 := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have e2 : G (B / A / s) = G s := by
      simp only [hG]
      congr 2
      have : A * (B / A / s) - B / (B / A / s) = -(A * s - B / s) := by field_simp; ring
      rw [this, neg_sq]
    simp only [e1, e2, smul_eq_mul]
    field_simp
  have hB2 : IntegrableOn (fun s => (B / s ^ 2) * G s) (Ioi 0) :=
    (hint1.sub (hGi.const_mul A)).congr_fun (fun s _ => by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hsplit : ∫ s in Ioi (0:ℝ), (A + B / s ^ 2) * G s
      = A * (∫ s in Ioi (0:ℝ), G s) + ∫ s in Ioi (0:ℝ), (B / s ^ 2) * G s := by
    rw [← integral_const_mul, ← integral_add (hGi.const_mul A) hB2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only; ring)
  rw [hsplit, hinv] at htot
  rw [eq_div_iff (by positivity)]
  linarith

lemma laplace_exp {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫ s in Ioi (0:ℝ), rexp (-(a ^ 2 * s ^ 2) - r ^ 2 / (4 * s ^ 2)) = √π / (2 * a) * rexp (-(a * r)) := by
  rcases hr.eq_or_lt with rfl | hr
  · have := integral_gaussian_Ioi (a ^ 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, mul_zero,
      neg_zero, exp_zero, mul_one]
    simp only [neg_mul] at this
    rw [this, Real.sqrt_div pi_pos.le, Real.sqrt_sq ha.le]
    field_simp
  · rw [← glasser_pos ha (half_pos hr), ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0:ℝ) < s := hs
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring

lemma integral_cos_gaussian (x : E3) {s : ℝ} (hs : 0 < s) :
    ∫ k : E3, Real.cos (inner ℝ x k) * rexp (-(s ^ 2 * ‖k‖ ^ 2))
      = (√π / s) ^ 3 * rexp (-(‖x‖ ^ 2 / (4 * s ^ 2))) := by
  have hb : 0 < ((s ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E3) hb Complex.I x
  have hint : Integrable (fun k : E3 =>
      Complex.exp (-((s ^ 2 : ℝ) : ℂ) * (‖k‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ x k : ℝ) : ℂ))) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb Complex.I x
  have hre := congrArg Complex.re h
  have h1 : (∫ k : E3, Complex.exp (-((s ^ 2 : ℝ) : ℂ) * (‖k‖ : ℂ) ^ 2
      + Complex.I * ((inner ℝ x k : ℝ) : ℂ))).re
      = ∫ k : E3, Real.cos (inner ℝ x k) * rexp (-(s ^ 2 * ‖k‖ ^ 2)) := by
    have := integral_re hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only
    rw [Complex.exp_re]
    have e0 : -((s ^ 2 : ℝ) : ℂ) * (‖k‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ x k : ℝ) : ℂ)
        = ((-(s ^ 2 * ‖k‖ ^ 2) : ℝ) : ℂ) + ((inner ℝ x k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e1 : (((-(s ^ 2 * ‖k‖ ^ 2) : ℝ) : ℂ) + ((inner ℝ x k : ℝ) : ℂ) * Complex.I).re
        = -(s ^ 2 * ‖k‖ ^ 2) := by
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]; ring
    have e2 : (((-(s ^ 2 * ‖k‖ ^ 2) : ℝ) : ℂ) + ((inner ℝ x k : ℝ) : ℂ) * Complex.I).im
        = inner ℝ x k := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, Complex.ofReal_im]; ring
    rw [e0, e1, e2]; ring
  have h2 : (((π : ℂ) / ((s ^ 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ E3 : ℂ) / 2)
      * Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * ((s ^ 2 : ℝ) : ℂ))))
      = (((√π / s) ^ 3 * rexp (-(‖x‖ ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) := by
    have e1 : ((π : ℂ) / ((s ^ 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ E3 : ℂ) / 2)
        = (((√π / s) ^ 3 : ℝ) : ℂ) := by
      have hq : 0 ≤ √π / s := by positivity
      have : (π : ℝ) / s ^ 2 = (√π / s) ^ 2 := by rw [div_pow, Real.sq_sqrt pi_pos.le]
      rw [← Complex.ofReal_div, this, finrank_euclideanSpace, Fintype.card_fin]
      rw [show (((3:ℕ) : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq]
      norm_num
    rw [e1]
    push_cast
    congr 2
    rw [Complex.I_sq]; ring
  rw [h1] at hre
  rw [hre, h2, Complex.ofReal_re]

lemma integral_cube_exp {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi (0:ℝ), 2 * s ^ 3 * rexp (-(s ^ 2 * b)) = 1 / b ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := b) two_pos (by norm_num) hb
  have h' : ∫ s in Ioi (0:ℝ), 2 * s ^ 3 * rexp (-(s ^ 2 * b))
      = 2 * ∫ s in Ioi (0:ℝ), s ^ (3:ℝ) * rexp (-b * s ^ (2:ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have e3 : s ^ (3:ℝ) = s ^ 3 := by exact_mod_cast Real.rpow_natCast s 3
    have e2 : s ^ (2:ℝ) = s ^ 2 := by exact_mod_cast Real.rpow_natCast s 2
    simp only [e3, e2]
    rw [show -(s ^ 2 * b) = -b * s ^ 2 by ring]; ring
  rw [h', h]
  have e : (-(3 + 1) / 2 : ℝ) = -((2:ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg hb.le, Real.rpow_natCast, show ((3:ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two]
  field_simp

lemma integrableOn_cube_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => 2 * s ^ 3 * rexp (-(s ^ 2 * b))) (Ioi 0) := by
  by_contra h
  have := integral_undef h
  rw [integral_cube_exp hb] at this
  have : 0 < 1 / b ^ 2 := by positivity
  linarith

lemma integrable_inv_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun k : E3 => 1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
  refine Integrable.mono' (h.const_mul ((1 + 1 / a ^ 2) ^ 2)) ?_ ?_
  · have : Continuous (fun k : E3 => 1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2) :=
      continuous_const.div (by fun_prop) (fun k => by positivity)
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k => ?_
    have e : (1 + ‖k‖ ^ 2) ^ (-(4:ℝ) / 2) = 1 / (1 + ‖k‖ ^ 2) ^ 2 := by
      rw [show (-(4:ℝ) / 2) = -((2:ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, one_div]
    rw [e, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : (1 + 1 / a ^ 2) * (a ^ 2 + ‖k‖ ^ 2) = 1 + ‖k‖ ^ 2 + (a ^ 2 + ‖k‖ ^ 2 / a ^ 2) := by
      field_simp; ring
    rw [this]
    linarith [show 0 ≤ a ^ 2 + ‖k‖ ^ 2 / a ^ 2 by positivity]

lemma integrable_cos_inv_sq {a : ℝ} (ha : 0 < a) (x : E3) :
    Integrable (fun k : E3 => Real.cos (inner ℝ x k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)) := by
  refine Integrable.mono' (integrable_inv_sq ha) ?_ ?_
  · have h1 : Continuous (fun k : E3 => 1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2) :=
      continuous_const.div (by fun_prop) (fun k => by positivity)
    have h2 : Continuous (fun k : E3 => Real.cos (inner ℝ x k)) := by fun_prop
    exact (h2.mul h1).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k => ?_
    have hp : 0 < 1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2 := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_of_le_one_left hp.le (Real.abs_cos_le_one _)

/-- Fourier transform of `exp (-a‖x‖)` on `ℝ³`. -/
theorem integral_cos_inv_sq {a : ℝ} (ha : 0 < a) (x : E3) :
    ∫ k : E3, Real.cos (inner ℝ x k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)
      = π ^ 2 / a * rexp (-(a * ‖x‖)) := by
  let F : E3 → ℝ → ℝ := fun k s =>
    Real.cos (inner ℝ x k) * (2 * s ^ 3 * rexp (-(s ^ 2 * (a ^ 2 + ‖k‖ ^ 2))))
  have hinner : ∀ k : E3, ∫ s in Ioi (0:ℝ), F k s
      = Real.cos (inner ℝ x k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2) := by
    intro k
    simp only [F]
    rw [integral_const_mul, integral_cube_exp (by positivity)]
  have hFc : Continuous (Function.uncurry F) := by simp only [F, Function.uncurry_def]; fun_prop
  have hF : Integrable (Function.uncurry F) ((volume : Measure E3).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hFc.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun k => ?_
      exact Integrable.const_mul (integrableOn_cube_exp (b := a ^ 2 + ‖k‖ ^ 2) (by positivity))
        (Real.cos (inner ℝ x k))
    · have : (fun k : E3 => ∫ s in Ioi (0:ℝ), ‖Function.uncurry F (k, s)‖)
          = fun k => ‖Real.cos (inner ℝ x k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)‖ := by
        funext k
        have hp : 0 < 1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2 := by positivity
        rw [norm_mul, Real.norm_of_nonneg hp.le, ← integral_cube_exp (b := a ^ 2 + ‖k‖ ^ 2) (by positivity),
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs0 : (0:ℝ) < s := hs
        simp only [Function.uncurry, F]
        rw [norm_mul, Real.norm_of_nonneg (by positivity :
          0 ≤ 2 * s ^ 3 * rexp (-(s ^ 2 * (a ^ 2 + ‖k‖ ^ 2))))]
      rw [this]
      exact (integrable_cos_inv_sq ha x).norm
  calc ∫ k : E3, Real.cos (inner ℝ x k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)
      = ∫ k : E3, ∫ s in Ioi (0:ℝ), F k s := by simp only [hinner]
    _ = ∫ s in Ioi (0:ℝ), ∫ k : E3, F k s := integral_integral_swap hF
    _ = ∫ s in Ioi (0:ℝ), 2 * √π ^ 3 * rexp (-(a ^ 2 * s ^ 2) - ‖x‖ ^ 2 / (4 * s ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs0 : (0:ℝ) < s := hs
        have e : ∀ k : E3, F k s = 2 * s ^ 3 * rexp (-(a ^ 2 * s ^ 2))
            * (Real.cos (inner ℝ x k) * rexp (-(s ^ 2 * ‖k‖ ^ 2))) := by
          intro k
          simp only [F]
          rw [show -(s ^ 2 * (a ^ 2 + ‖k‖ ^ 2)) = -(a ^ 2 * s ^ 2) + -(s ^ 2 * ‖k‖ ^ 2) by ring,
            Real.exp_add]
          ring
        simp only [e]
        rw [integral_const_mul, integral_cos_gaussian x hs0, sub_eq_add_neg, Real.exp_add]
        field_simp
    _ = π ^ 2 / a * rexp (-(a * ‖x‖)) := by
        rw [integral_const_mul, laplace_exp ha (norm_nonneg x)]
        have h4 : √π ^ 3 * √π = π ^ 2 := by
          rw [← pow_succ, show 3 + 1 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt pi_pos.le]
        calc 2 * √π ^ 3 * (√π / (2 * a) * rexp (-(a * ‖x‖)))
            = (√π ^ 3 * √π) / a * rexp (-(a * ‖x‖)) := by field_simp
          _ = _ := by rw [h4]

end Morse
