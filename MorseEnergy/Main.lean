import MorseEnergy.Fourier
import MorseEnergy.PolyCheck

/-!
# Lower bound for the energy of Morse clusters in `ℝ³`

Potential `V(r) = exp (2α(1-r)) - 2 exp (α(1-r))` (minimum `-1` at `r = 1`).
A certificate that passes `check` gives `E ≥ -B·N` for **every** `N` and **every**
configuration, counting each pair once.

Idea (Ruelle, Cohn–Kumar): `g(r) = ∑ c_j exp (-j h r)` with `g ≤ V` and Fourier transform `≥ 0`
gives `E ≥ -N g(0)/2`. With `u = exp (-h r)` both conditions are about integer polynomials.
-/

open Real MeasureTheory Set PolyCheck

namespace Morse

/-- Reduced Morse potential. -/
noncomputable def V (α r : ℝ) : ℝ := rexp (2 * α * (1 - r)) - 2 * rexp (α * (1 - r))

/-- `∑ c_k exp (-(j+k) h r)`. -/
noncomputable def gsum (h r : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | j, c :: l => c * rexp (-(j * h * r)) + gsum h r (j + 1) l

/-- `∑ c_k (j+k) / ((j+k)² + q)²`: the Fourier transform, up to a positive factor. -/
noncomputable def fsum (q : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | j, c :: l => c * j / ((j:ℝ) ^ 2 + q) ^ 2 + fsum q (j + 1) l

/-- Numerator and denominator of `fsum` as integer polynomials in `q`. -/
def nd : ℕ → List ℤ → List ℤ × List ℤ
  | _, [] => ([], [1])
  | j, c :: l =>
    let r := nd (j + 1) l
    let s : List ℤ := [(j:ℤ) ^ 4, 2 * (j:ℤ) ^ 2, 1]
    (add (smul (c * j) r.2) (mul s r.1), mul s r.2)

lemma gsum_eq (h r : ℝ) (l : List ℤ) (j : ℕ) :
    gsum h r j l = rexp (-(h * r)) ^ j * ev l (rexp (-(h * r))) := by
  induction l generalizing j with
  | nil => simp [gsum]
  | cons c l ih =>
    have e : rexp (-(j * h * r)) = rexp (-(h * r)) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [gsum, ih, ev_cons, e]; ring

lemma nd_spec {q : ℝ} (hq : 0 ≤ q) (l : List ℤ) {j : ℕ} (hj : 0 < j) :
    0 < ev (nd j l).2 q ∧ fsum q j l * ev (nd j l).2 q = ev (nd j l).1 q := by
  induction l generalizing j with
  | nil => simp [nd, fsum]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.succ_pos j)
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    have hs : ev [(j:ℤ) ^ 4, 2 * (j:ℤ) ^ 2, 1] q = ((j:ℝ) ^ 2 + q) ^ 2 := by
      simp only [ev_cons, ev_nil]; push_cast; ring
    have hp : 0 < ((j:ℝ) ^ 2 + q) ^ 2 := by positivity
    simp only [nd, fsum, ev_mul, ev_add, ev_smul, hs]
    refine ⟨mul_pos hp h1, ?_⟩
    rw [← h2]
    push_cast
    field_simp

lemma fsum_nonneg {q : ℝ} (hq : 0 ≤ q) {l : List ℤ} {j : ℕ} (hj : 0 < j)
    (h : 0 ≤ ev (nd j l).1 q) : 0 ≤ fsum q j l := by
  obtain ⟨h1, h2⟩ := nd_spec hq l hj
  rw [← h2] at h
  exact nonneg_of_mul_nonneg_left h h1

/-- Structure factor: `|∑ exp (i⟪xᵢ,k⟫)|²`. -/
noncomputable def S {N : ℕ} (x : Fin N → E3) (k : E3) : ℝ :=
  ∑ i, ∑ l, Real.cos (inner ℝ (x i - x l) k)

lemma S_nonneg {N : ℕ} (x : Fin N → E3) (k : E3) : 0 ≤ S x k := by
  have : S x k = (∑ i, Real.cos (inner ℝ (x i) k)) ^ 2 + (∑ i, Real.sin (inner ℝ (x i) k)) ^ 2 := by
    simp only [S, inner_sub_left, Real.cos_sub, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  rw [this]; positivity

lemma term_integral {N : ℕ} (x : Fin N → E3) {a : ℝ} (ha : 0 < a) :
    Integrable (fun k : E3 => S x k * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)) ∧
    ∫ k : E3, S x k * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)
      = π ^ 2 / a * ∑ i, ∑ l, rexp (-(a * ‖x i - x l‖)) := by
  have hI : ∀ i l, Integrable (fun k : E3 =>
      Real.cos (inner ℝ (x i - x l) k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2)) :=
    fun i l => integrable_cos_inv_sq ha _
  have e : (fun k : E3 => S x k * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2))
      = fun k => ∑ i, ∑ l, Real.cos (inner ℝ (x i - x l) k) * (1 / (a ^ 2 + ‖k‖ ^ 2) ^ 2) := by
    funext k; simp only [S, Finset.sum_mul]
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hI i l, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hI i l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hI i l, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => integral_cos_inv_sq ha _

lemma gsum_integral {N : ℕ} (x : Fin N → E3) {h : ℝ} (hh : 0 < h) (l : List ℤ) {j : ℕ} (hj : 0 < j) :
    Integrable (fun k : E3 => S x k * fsum (‖k‖ ^ 2 / h ^ 2) j l) ∧
    ∫ k : E3, S x k * fsum (‖k‖ ^ 2 / h ^ 2) j l
      = π ^ 2 * h ^ 3 * ∑ i, ∑ m, gsum h ‖x i - x m‖ j l := by
  induction l generalizing j with
  | nil => simp [fsum, gsum]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.succ_pos j)
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    have hjh : (0:ℝ) < j * h := by positivity
    obtain ⟨t1, t2⟩ := term_integral x hjh
    have e : (fun k : E3 => S x k * fsum (‖k‖ ^ 2 / h ^ 2) j (c :: l))
        = fun k => (c * j * h ^ 4) * (S x k * (1 / ((j * h) ^ 2 + ‖k‖ ^ 2) ^ 2))
          + S x k * fsum (‖k‖ ^ 2 / h ^ 2) (j + 1) l := by
      funext k
      have e1 : ((j:ℝ) ^ 2 + ‖k‖ ^ 2 / h ^ 2) ^ 2 = ((j * h) ^ 2 + ‖k‖ ^ 2) ^ 2 / h ^ 4 := by
        field_simp
      have hp : ((j * h) ^ 2 + ‖k‖ ^ 2) ^ 2 ≠ 0 := by positivity
      simp only [fsum, e1]
      field_simp
    rw [e]
    refine ⟨(t1.const_mul _).add h1, ?_⟩
    rw [integral_add (t1.const_mul _) h1, integral_const_mul, t2, h2]
    simp only [gsum, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    congr 1
    field_simp

/-- `g` is of positive type on `ℝ³`. -/
theorem gsum_posdef {N : ℕ} (x : Fin N → E3) {h : ℝ} (hh : 0 < h) (l : List ℤ) {j : ℕ} (hj : 0 < j)
    (hF : ∀ q : ℝ, 0 ≤ q → 0 ≤ fsum q j l) : 0 ≤ ∑ i, ∑ m, gsum h ‖x i - x m‖ j l := by
  have h2 := (gsum_integral x hh l hj).2
  have h3 : 0 ≤ ∫ k : E3, S x k * fsum (‖k‖ ^ 2 / h ^ 2) j l :=
    integral_nonneg fun k => mul_nonneg (S_nonneg x k) (hF _ (by positivity))
  rw [h2] at h3
  exact nonneg_of_mul_nonneg_right h3 (by positivity)

/-- `10¹²·(den·(lo² u^m - 2 hi) - C(u))`, with `lo, hi` in millionths. -/
def slack (m : ℕ) (C : List ℤ) (den lo hi : ℤ) : List ℤ :=
  add (smul (den * lo ^ 2) (List.replicate m 0 ++ [1]))
    (add [-(2 * hi * den * 10 ^ 6)] (smul (-(10 ^ 12)) C))

/-- The complete check, in integer arithmetic. -/
def check (m : ℕ) (C : List ℤ) (den lo hi DU DQ : ℤ) (iu iq : List ℤ) : Bool :=
  decide (0 < m) && decide (0 < den) && decide (0 < lo) && decide (0 < DU) && decide (0 < DQ) &&
  chkFin (hom DU (slack m C den lo hi)) (DU + 1) 0 iu && chkInf (hom DQ (nd m C).1) 0 iq

lemma ev_replicate (m : ℕ) (x : ℝ) : ev (List.replicate m 0 ++ [1]) x = x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.cons_append, ev_cons, ih]; push_cast; ring

lemma ev_one (l : List ℤ) : ev l 1 = (l.sum : ℤ) := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

/-- **General theorem.** A certificate that passes `check` gives a bound for every `N`. -/
theorem energy_ge {α : ℝ} {m : ℕ} {C : List ℤ} {den lo hi DU DQ : ℤ} {iu iq : List ℤ}
    (hα : 0 < α) (hlo : (lo:ℝ) / 10 ^ 6 ≤ rexp α) (hhi : rexp α ≤ (hi:ℝ) / 10 ^ 6)
    (hc : check m C den lo hi DU DQ iu iq = true) {N : ℕ} (x : Fin N → E3) :
    -((C.sum : ℤ) / (2 * den) : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V α (dist (x i) (x j)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hm, hden⟩, hlo0⟩, hDU⟩, hDQ⟩, hu⟩, hq⟩ := hc
  have hden' : (0:ℝ) < den := by exact_mod_cast hden
  have hlo' : (0:ℝ) < lo := by exact_mod_cast hlo0
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set h : ℝ := α / m with hh
  have hh0 : 0 < h := by positivity
  -- Fourier
  have hF : ∀ q : ℝ, 0 ≤ q → 0 ≤ fsum q m C := fun q hq0 => by
    refine fsum_nonneg hq0 hm (ev_nonneg_of_hom hDQ (chkInf_sound hq ?_))
    have : (0:ℝ) < DQ := by exact_mod_cast hDQ
    push_cast; positivity
  have hpd := gsum_posdef x hh0 C hm hF
  -- `g ≤ den * V`
  have hle : ∀ r : ℝ, 0 ≤ r → gsum h r m C ≤ den * V α r := by
    intro r hr
    set u := rexp (-(h * r)) with hu'
    have hu0 : 0 < u := exp_pos _
    have hu1 : u ≤ 1 := by rw [hu']; exact Real.exp_le_one_iff.2 (by nlinarith)
    have hDU' : (0:ℝ) < DU := by exact_mod_cast hDU
    have hs : 0 ≤ ev (slack m C den lo hi) u := by
      refine ev_nonneg_of_hom hDU (chkFin_sound hu ?_ ?_)
      · push_cast; positivity
      · push_cast; nlinarith
    simp only [slack, ev_add, ev_smul, ev_replicate, ev_cons, ev_nil] at hs
    push_cast at hs
    have hum : u ^ m = rexp (-(α * r)) := by
      rw [hu', ← Real.exp_nat_mul]; congr 1; rw [hh]; field_simp
    have hV : V α r = (rexp α) ^ 2 * (u ^ m) ^ 2 - 2 * rexp α * u ^ m := by
      have e1 : rexp (α * (1 - r)) = rexp α * rexp (-(α * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : rexp (2 * α * (1 - r)) = (rexp α * rexp (-(α * r))) ^ 2 := by
        rw [← e1, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hum, V, e1, e2]; ring
    have hp : 0 < u ^ m := by positivity
    have h1 : ((lo:ℝ) / 10 ^ 6) ^ 2 ≤ (rexp α) ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : ev C u ≤ den * ((rexp α) ^ 2 * u ^ m - 2 * rexp α) := by
      have h3 : den * (((lo:ℝ) / 10 ^ 6) ^ 2 * u ^ m - 2 * ((hi:ℝ) / 10 ^ 6))
          ≤ den * ((rexp α) ^ 2 * u ^ m - 2 * rexp α) := by
        refine mul_le_mul_of_nonneg_left ?_ hden'.le
        have := mul_le_mul_of_nonneg_right h1 hp.le
        linarith
      refine le_trans ?_ h3
      rw [div_pow]
      linarith
    rw [gsum_eq, hV]
    calc u ^ m * ev C u ≤ u ^ m * (den * ((rexp α) ^ 2 * u ^ m - 2 * rexp α)) :=
          mul_le_mul_of_nonneg_left h2 hp.le
      _ = _ := by ring
  -- double sum = diagonal + twice the pairs
  have hsplit : ∑ i, ∑ j, gsum h ‖x i - x j‖ m C
      = N * ((C.sum : ℤ) : ℝ) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, gsum h ‖x i - x j‖ m C := by
    have h0 : gsum h 0 m C = ((C.sum : ℤ) : ℝ) := by simp [gsum_eq, ev_one]
    have h1 := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (fun i j => gsum h ‖x i - x j‖ m C)
    have h2 : ∀ i : Fin N, ∑ j, gsum h ‖x i - x j‖ m C
        = ((C.sum : ℤ) : ℝ) + ∑ j ∈ {i}ᶜ, gsum h ‖x j - x i‖ m C := by
      intro i
      rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, sub_self, norm_zero, h0]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
    have h3 : ∑ i, ∑ j ∈ Finset.Ioi i, (gsum h ‖x j - x i‖ m C + gsum h ‖x i - x j‖ m C)
        = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, gsum h ‖x i - x j‖ m C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev (x j)]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← h1, h3]
    simp
  have hE : ∑ i, ∑ j ∈ Finset.Ioi i, gsum h ‖x i - x j‖ m C
      ≤ den * ∑ i, ∑ j ∈ Finset.Ioi i, V α (dist (x i) (x j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [dist_eq_norm]
    exact hle _ (norm_nonneg _)
  rw [hsplit] at hpd
  have : 0 ≤ (N:ℝ) * ((C.sum : ℤ) : ℝ) + 2 * (den * ∑ i, ∑ j ∈ Finset.Ioi i, V α (dist (x i) (x j))) := by
    linarith
  rw [neg_mul, neg_le_iff_add_nonneg, div_mul_eq_mul_div]
  have e : (∑ i, ∑ j ∈ Finset.Ioi i, V α (dist (x i) (x j))) + ((C.sum : ℤ) : ℝ) * N / (2 * den)
      = ((N:ℝ) * ((C.sum : ℤ) : ℝ) + 2 * (den * ∑ i, ∑ j ∈ Finset.Ioi i, V α (dist (x i) (x j)))) / (2 * den) := by
    field_simp; ring
  rw [e]; positivity

end Morse
