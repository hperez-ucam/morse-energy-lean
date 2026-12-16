import MorseEnergy.Bounds

/-!
# Values of `α` for real materials: sodium, silver and C₆₀

`α = 3.148` (Na) and `α = 4.264` (Ag): Girifalco and Weizer, 1959. `α = 13.62` (C₆₀): Doye and Wales, 1996.
At the end, the seven statements written with Mathlib notions only.
-/

open Real PolyCheck

namespace Morse

/-- Bounds for `exp α` from the Taylor series of `exp (α/k)`, with `α/k ≤ 1`. -/
lemma exp_bounds {a x lo hi : ℝ} {k : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : a = k * x)
    (hlo : 0 ≤ lo)
    (h1 : lo ≤ ∑ i ∈ Finset.range 20, x ^ i / (i.factorial : ℝ))
    (h2 : ∑ i ∈ Finset.range 20, x ^ i / (i.factorial : ℝ)
      + x ^ 20 * (20 + 1) / ((20).factorial * 20) ≤ hi) :
    lo ^ k ≤ rexp a ∧ rexp a ≤ hi ^ k := by
  have e : rexp a = rexp x ^ k := by rw [ha, Real.exp_nat_mul]
  have l1 := h1.trans (Real.sum_le_exp_of_nonneg hx0 20)
  have l2 := (Real.exp_bound' hx0 hx1 (n := 20) (by norm_num)).trans (by exact_mod_cast h2)
  rw [e]
  exact ⟨pow_le_pow_left₀ hlo l1 k, pow_le_pow_left₀ (exp_pos _).le l2 k⟩

/-! ### sodium: α = 3.148 -/

def CNa : List ℤ :=
  [-63878488, 1383228932, -44955300135, 788227017288, -8430184969027, 59176329889433,
   -285085369775346, 971230298211121, -2384855799054968, 4262457061070168, -5547958781509774,
   5203288676115158, -3425664496802633, 1502685344227080, -394487140850392, 46899509287338]
def UNa : List ℤ :=
  [3125, 756, 375, 374, 5960, 1397, 687, 1364, 10745, 1175, 18510, 1735, 420, 53378]
def QNa : List ℤ :=
  [64000, 32000, 12000, 13500, 243000, 182250, 1093500, 6561000]

theorem checkNa : check 3 CNa (10 ^ 6) 23289409 23289470 (10 ^ 5) (10 ^ 3) UNa QNa = true := by
  decide +kernel

/-- Sodium, `α = 3.148`: `E ≥ -18.4529 · N`. -/
theorem energy_ge_Na {N : ℕ} (x : Fin N → E3) :
    -(184529 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V (787 / 250 : ℝ) (dist (x i) (x j)) := by
  obtain ⟨e1, e2⟩ := exp_bounds (a := (787 / 250 : ℝ)) (x := 787 / 1000) (k := 4)
    (lo := 439359228470647 / 200000000000000) (hi := 549199035588309 / 250000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlo : ((23289409 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp (787 / 250 : ℝ) := le_trans (by norm_num) e1
  have hhi : rexp (787 / 250 : ℝ) ≤ ((23289470 : ℤ) : ℝ) / 10 ^ 6 := e2.trans (by norm_num)
  have h := energy_ge (by norm_num) hlo hhi checkNa x
  have hs : CNa.sum = 36905755 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

/-! ### silver: α = 4.264 -/

def CAg : List ℤ :=
  [-256074452, 14630044836, -695423137670, 15980716289604, -212694986947122, 1819479139188253,
   -10668743754900360, 44724884124734982, -137863912879530194, 318161465012484199,
   -555152574429470519, 734031104290211510, -731141221600805904, 539951481919368003,
   -286755634693057497, 103570335183304698, -22783597653418201, 2304330680865712]
def UAg : List ℤ :=
  [1562, 384, 191, 47, 95, 6107, 2862, 693, 343, 342, 10921, 1194, 293, 1171, 18449, 216, 215,
   54916]
def QAg : List ℤ :=
  [64000, 32000, 12000, 216000, 162000, 243000, 729000, 5832000]

theorem checkAg : check 5 CAg (10 ^ 6) 71093760 71093821 (10 ^ 5) (10 ^ 3) UAg QAg = true := by
  decide +kernel

/-- Silver, `α = 4.264`: `E ≥ -9.575 · N`. -/
theorem energy_ge_Ag {N : ℕ} (x : Fin N → E3) :
    -(95750 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V (533 / 125 : ℝ) (dist (x i) (x j)) := by
  obtain ⟨e1, e2⟩ := exp_bounds (a := (533 / 125 : ℝ)) (x := 533 / 625) (k := 5)
    (lo := 1173103521546513 / 500000000000000) (hi := 2346207043093027 / 1000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlo : ((71093760 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp (533 / 125 : ℝ) := le_trans (by norm_num) e1
  have hhi : rexp (533 / 125 : ℝ) ≤ ((71093821 : ℤ) : ℝ) / 10 ^ 6 := e2.trans (by norm_num)
  have h := energy_ge (by norm_num) hlo hhi checkAg x
  have hs : CAg.sum = 19149878 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

/-! ### C₆₀: α = 13.62 -/

def CC60 : List ℤ :=
  [-1644884148631, -22580861151782225, 631117681207093251, -8342178164396824437,
   69301085518965557644, -405411521550759255893, 1773583552068981872721,
   -6014686116378823389372, 16174910249421639283508, -34994319918960044743771,
   61433168120636363826536, -87858237555239158120377, 102350418945355196106431,
   -96717049403437351407552, 73483994401914469936409, -44235943165198459330486,
   20617713339572509894414, -7174707045012469273832, 1754499568805755275213,
   -268943560139263597332, 19442665611687246127]
def UC60 : List ℤ :=
  [25000, 585, 72, 74344]
def QC60 : List ℤ :=
  [32000, 4000, 2250, 38250, 19125, 11953, 53789, 40341, 50427, 126067, 378202, 1512808]

theorem checkC60 : check 10 CC60 (10 ^ 6) 822414660463 822414660524 (10 ^ 5) (10 ^ 3) UC60 QC60 = true := by
  decide +kernel

/-- C₆₀, `α = 13.62`: `E ≥ -7.1092 · N`. -/
theorem energy_ge_C60 {N : ℕ} (x : Fin N → E3) :
    -(71092 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V (681 / 50 : ℝ) (dist (x i) (x j)) := by
  obtain ⟨e1, e2⟩ := exp_bounds (a := (681 / 50 : ℝ)) (x := 681 / 700) (k := 14)
    (lo := 2645492220905707 / 1000000000000000) (hi := 661373055226427 / 250000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlo : ((822414660463 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp (681 / 50 : ℝ) := le_trans (by norm_num) e1
  have hhi : rexp (681 / 50 : ℝ) ≤ ((822414660524 : ℤ) : ℝ) / 10 ^ 6 := e2.trans (by norm_num)
  have h := energy_ge (by norm_num) hlo hhi checkC60 x
  have hs : CC60.sum = 14218346 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

end Morse

/-! ### The same statements, without any project definition -/

theorem morse_energy_three (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(233969 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * 3 * (1 - dist (x i) (x j)))
        - 2 * Real.exp (3 * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_3 x

theorem morse_energy_six (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(74643 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * 6 * (1 - dist (x i) (x j)))
        - 2 * Real.exp (6 * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_6 x

theorem morse_energy_ten (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(69055 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * 10 * (1 - dist (x i) (x j)))
        - 2 * Real.exp (10 * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_10 x

theorem morse_energy_fourteen (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(71099 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * 14 * (1 - dist (x i) (x j)))
        - 2 * Real.exp (14 * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_14 x

theorem morse_energy_sodium (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(184529 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * (787 / 250) * (1 - dist (x i) (x j)))
        - 2 * Real.exp ((787 / 250) * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_Na x

theorem morse_energy_silver (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(95750 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * (533 / 125) * (1 - dist (x i) (x j)))
        - 2 * Real.exp ((533 / 125) * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_Ag x

theorem morse_energy_C60 (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    -(71092 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (Real.exp (2 * (681 / 50) * (1 - dist (x i) (x j)))
        - 2 * Real.exp ((681 / 50) * (1 - dist (x i) (x j)))) :=
  Morse.energy_ge_C60 x

#print axioms morse_energy_three
#print axioms morse_energy_six
#print axioms morse_energy_ten
#print axioms morse_energy_fourteen
#print axioms morse_energy_sodium
#print axioms morse_energy_silver
#print axioms morse_energy_C60
