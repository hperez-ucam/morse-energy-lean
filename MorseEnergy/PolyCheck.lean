import Mathlib

/-!
# Positivity checker for integer polynomials

A polynomial is the list of its coefficients (increasing degree). `chkFin` and `chkInf` are
functions over `ℤ` evaluated by Lean's kernel; here they are proved correct.
-/

namespace PolyCheck

/-- Value of the polynomial at a real number. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * ev l x

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def smul (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => (a * c) :: smul a l

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- `shift a p` is `p (x + a)`. -/
def shift (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => let s := shift a l; add [c] (add (0 :: s) (smul a s))

/-- `dil w p` is `p (w x)`. -/
def dil (w : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => c :: smul w (dil w l)

/-- Homogenization: `hom D p` at `D x` is `D ^ degree * p x`. -/
def hom (D : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => (c * D ^ l.length) :: hom D l

def allNN : List ℤ → Bool
  | [] => true
  | c :: l => decide (0 ≤ c) && allNN l

/-- `p ≥ 0` on `[a, a + w]`. -/
def okInt (p : List ℤ) (a w : ℤ) : Bool :=
  let q := dil w (shift a p)
  decide (0 < w) && decide (0 ≤ q.headD 0) && allNN (shift 1 q.reverse)

/-- `p ≥ 0` on `[a, top]`, with the given widths. -/
def chkFin (p : List ℤ) (top : ℤ) : ℤ → List ℤ → Bool
  | a, [] => decide (top ≤ a)
  | a, w :: ws => okInt p a w && chkFin p top (a + w) ws

/-- `p ≥ 0` on `[a, ∞)`, with the given widths. -/
def chkInf (p : List ℤ) : ℤ → List ℤ → Bool
  | a, [] => allNN (shift a p)
  | a, w :: ws => okInt p a w && chkInf p (a + w) ws

@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (c : ℤ) (l : List ℤ) (x : ℝ) : ev (c :: l) x = c + x * ev l x := rfl

@[simp] lemma ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_smul (a : ℤ) (p : List ℤ) (x : ℝ) : ev (smul a p) x = a * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons c p ih => simp only [smul, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_mul (p q : List ℤ) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_shift (a : ℤ) (p : List ℤ) (x : ℝ) : ev (shift a p) x = ev p (x + a) := by
  induction p with
  | nil => simp [shift]
  | cons c p ih => simp only [shift, ev_add, ev_smul, ev_cons, ev_nil, ih]; push_cast; ring

@[simp] lemma ev_dil (w : ℤ) (p : List ℤ) (x : ℝ) : ev (dil w p) x = ev p (w * x) := by
  induction p with
  | nil => simp [dil]
  | cons c p ih => simp only [dil, ev_smul, ev_cons, ih]; ring

lemma ev_hom (D : ℤ) (p : List ℤ) (x : ℝ) :
    D * ev (hom D p) (D * x) = (D:ℝ) ^ p.length * ev p x := by
  induction p with
  | nil => simp [hom]
  | cons c p ih =>
    simp only [hom, ev_cons, List.length_cons]
    push_cast
    calc (D:ℝ) * (c * D ^ p.length + D * x * ev (hom D p) (D * x))
        = D * (c * D ^ p.length) + D * x * (D * ev (hom D p) (D * x)) := by ring
      _ = _ := by rw [ih]; ring

lemma ev_append (p q : List ℤ) (x : ℝ) : ev (p ++ q) x = ev p x + x ^ p.length * ev q x := by
  induction p with
  | nil => simp
  | cons c p ih => simp only [List.cons_append, ev_cons, ih, List.length_cons]; ring

lemma ev_reverse (p : List ℤ) {s : ℝ} (hs : s ≠ 0) :
    s * ev p s = s ^ p.length * ev p.reverse (1 / s) := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [List.reverse_cons, ev_append, ev_cons, ev_nil, List.length_cons, List.length_reverse]
    have h : s ^ p.length * (1 / s) ^ p.length = 1 := by rw [← mul_pow, mul_one_div_cancel hs, one_pow]
    calc s * (c + s * ev p s) = s * c + s * (s * ev p s) := by ring
      _ = s * c * (s ^ p.length * (1 / s) ^ p.length) + s * (s ^ p.length * ev p.reverse (1 / s)) := by
          rw [ih, h]; ring
      _ = _ := by ring

lemma ev_nonneg_of_allNN {p : List ℤ} (h : allNN p = true) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev p x := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [allNN, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0:ℝ) ≤ c := by exact_mod_cast h.1
    have := mul_nonneg hx (ih h.2)
    simp only [ev_cons]; linarith

lemma ev_zero (p : List ℤ) : ev p 0 = (p.headD 0 : ℤ) := by cases p <;> simp

lemma okInt_sound {p : List ℤ} {a w : ℤ} (h : okInt p a w = true) {x : ℝ}
    (h1 : (a:ℝ) ≤ x) (h2 : x ≤ a + w) : 0 ≤ ev p x := by
  simp only [okInt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, h0⟩, hN⟩ := h
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  set q := dil w (shift a p) with hq
  set s := (x - a) / w with hs
  have hx : ev p x = ev q s := by
    rw [hq, ev_dil, ev_shift, hs, mul_div_cancel₀ _ hw'.ne', sub_add_cancel]
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hw'.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hw']; linarith
  rw [hx]
  rcases hs0.eq_or_lt with h00 | hpos
  · rw [← h00, ev_zero]; exact_mod_cast h0
  · have hr := ev_reverse q hpos.ne'
    have h3 : 0 ≤ ev (shift 1 q.reverse) (1 / s - 1) :=
      ev_nonneg_of_allNN hN (by rw [sub_nonneg, le_div_iff₀ hpos]; linarith)
    rw [ev_shift] at h3
    simp only [Int.cast_one, sub_add_cancel] at h3
    have h4 : 0 ≤ s * ev q s := by rw [hr]; positivity
    exact nonneg_of_mul_nonneg_right h4 hpos

lemma chkFin_sound {p : List ℤ} {top : ℤ} {ws : List ℤ} {a : ℤ} (h : chkFin p top a ws = true)
    {x : ℝ} (h1 : (a:ℝ) ≤ x) (h2 : x < top) : 0 ≤ ev p x := by
  induction ws generalizing a with
  | nil =>
    simp only [chkFin, decide_eq_true_eq] at h
    have : (top:ℝ) ≤ a := by exact_mod_cast h
    linarith
  | cons w ws ih =>
    simp only [chkFin, Bool.and_eq_true] at h
    rcases le_total x (a + w) with hle | hle
    · exact okInt_sound h.1 h1 hle
    · exact ih h.2 (by push_cast; exact hle)

lemma chkInf_sound {p : List ℤ} {ws : List ℤ} {a : ℤ} (h : chkInf p a ws = true)
    {x : ℝ} (h1 : (a:ℝ) ≤ x) : 0 ≤ ev p x := by
  induction ws generalizing a with
  | nil =>
    have := ev_nonneg_of_allNN (p := shift a p) h (x := x - a) (by linarith)
    simpa using this
  | cons w ws ih =>
    simp only [chkInf, Bool.and_eq_true] at h
    rcases le_total x (a + w) with hle | hle
    · exact okInt_sound h.1 h1 hle
    · exact ih h.2 (by push_cast; exact hle)

lemma ev_nonneg_of_hom {p : List ℤ} {D : ℤ} (hD : 0 < D) {x : ℝ} (h : 0 ≤ ev (hom D p) (D * x)) :
    0 ≤ ev p x := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h1 : 0 ≤ (D:ℝ) ^ p.length * ev p x := by rw [← ev_hom]; positivity
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

end PolyCheck
