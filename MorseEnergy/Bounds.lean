import MorseEnergy.Main

/-!
# The four standard values of `α`: 3, 6, 10 and 14

The certificates are lists of integers, checked by Lean's kernel with `decide +kernel`.
-/

open Real PolyCheck

namespace Morse

/-! ### α = 3 -/

def C3 : List ℤ :=
  [-40171476, -124334162, 7170121215, -172492386330, 2314522558677, -19366495087531,
   108065417389491, -418179278432576, 1149134600847644, -2270298162015578, 3231601718089259,
   -3283334299106774, 2322201446739554, -1086264243567534, 302130074625468, -37839768475664]
def U3 : List ℤ :=
  [6250, 732, 5813, 2725, 1320, 5197, 4872, 2284, 2212, 17149, 3215, 753, 47479]
def Q3 : List ℤ :=
  [64000, 64000, 32000, 10000, 340000, 255000, 1530000]

theorem check3 : check 3 C3 (10 ^ 6) 20085536 20085537 (10 ^ 5) (10 ^ 3) U3 Q3 = true := by
  decide +kernel

/-- Every Morse cluster with `α = 3` satisfies `E ≥ -23.3969 · N`. -/
theorem energy_ge_3 {N : ℕ} (x : Fin N → E3) :
    -(233969 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V 3 (dist (x i) (x j)) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : rexp 3 = rexp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo : ((20085536 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp 3 := by
    rw [e]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1.le 3); norm_num
  have hhi : rexp 3 ≤ ((20085537 : ℤ) : ℝ) / 10 ^ 6 := by
    rw [e]; refine (pow_le_pow_left₀ (exp_pos 1).le h2.le 3).trans ?_; norm_num
  have h := energy_ge (by norm_num) hlo hhi check3 x
  have hs : C3.sum = 46793683 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

/-! ### α = 6 -/

def C6 : List ℤ :=
  [-200388989098, 10426830014115, -237696236256359, 3156758253988834, -27574151761537195,
   169600207007394584, -767224628446945058, 2628371199390637369, -6954031237564276713,
   14386667369109364036, -23423911855149203166, 30044215064227437063, -30215634085643356976,
   23558242886112517096, -13953226482002451864, 6067745510990638982, -1826881498542856308,
   340243819532712996, -29531405703903887]
def U6 : List ℤ :=
  [6250, 1464, 720, 178, 89, 44, 5703, 2673, 1295, 159, 318, 10138, 4435, 2079, 1007, 495, 122,
   122, 62710]
def Q6 : List ℤ :=
  [64000, 4000, 2125, 70125, 35062, 21914, 12326, 209552, 419104, 1676416, 10058496]

theorem check6 : check 6 C6 (10 ^ 6) 403428793 403428794 (10 ^ 5) (10 ^ 3) U6 Q6 = true := by
  decide +kernel

/-- Every Morse cluster with `α = 6` satisfies `E ≥ -7.4643 · N`. -/
theorem energy_ge_6 {N : ℕ} (x : Fin N → E3) :
    -(74643 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V 6 (dist (x i) (x j)) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : rexp 6 = rexp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo : ((403428793 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp 6 := by
    rw [e]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1.le 6); norm_num
  have hhi : rexp 6 ≤ ((403428794 : ℤ) : ℝ) / 10 ^ 6 := by
    rw [e]; refine (pow_le_pow_left₀ (exp_pos 1).le h2.le 6).trans ?_; norm_num
  have h := energy_ge (by norm_num) hlo hhi check6 x
  have hs : C6.sum = 14928451 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

/-! ### α = 10 -/

def C10 : List ℤ :=
  [-101906447536582, 4385686386178009, -85114518782097389, 998018289851128096,
   -7992398418369204271, 46760783613325569174, -208376480815546043219, 726821393234333346649,
   -2020817312852782773959, 4532266763739270165974, -8258014357645075705692,
   12261468396643000650476, -14826084156273829635889, 14532919955900433613645,
   -11444446722926821187444, 7133592920044532239116, -3439117980013492600899,
   1236536458573214974072, -312080036365485377108, 49316973420275827747, -3671387407977719697]
def U10 : List ℤ :=
  [6250, 2929, 1419, 698, 346, 86, 43, 21, 86, 11015, 4819, 564, 280, 139, 71306]
def Q10 : List ℤ :=
  [32000, 8000, 2500, 2656, 45156, 22578, 14111, 63500, 47625, 238126, 476252, 3810016]

theorem check10 : check 8 C10 (10 ^ 6) 22026465781 22026465807 (10 ^ 5) (10 ^ 3) U10 Q10 = true := by
  decide +kernel

/-- Every Morse cluster with `α = 10` satisfies `E ≥ -6.9055 · N`. -/
theorem energy_ge_10 {N : ℕ} (x : Fin N → E3) :
    -(69055 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V 10 (dist (x i) (x j)) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : rexp 10 = rexp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo : ((22026465781 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp 10 := by
    rw [e]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1.le 10); norm_num
  have hhi : rexp 10 ≤ ((22026465807 : ℤ) : ℝ) / 10 ^ 6 := by
    rw [e]; refine (pow_le_pow_left₀ (exp_pos 1).le h2.le 10).trans ?_; norm_num
  have h := energy_ge (by norm_num) hlo hhi check10 x
  have hs : C10.sum = 13810809 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

/-! ### α = 14 -/

def C14 : List ℤ :=
  [-2405288741948, -30214526535328663, 861540220841836793, -11603240390432976837,
   98101363297191322576, -583448053797275799895, 2592364774322947322671,
   -8920559088390363133350, 24320862820950508247368, -53301706110950600322456,
   94716279758291614765507, -137017348979643225659087, 161349285821696495372719,
   -154026717551022529962775, 118154276619042596068590, -71772689809396330846580,
   33738792513143085080444, -11835575354922072573836, 2916338086256375871779,
   -450256151553552664278, 32771259776566340987]
def U14 : List ℤ :=
  [12500, 10937, 1196, 147, 75221]
def Q14 : List ℤ :=
  [32000, 2000, 2125, 36125, 18062, 11289, 25400, 63500, 47625, 119063, 178594, 267891, 803674,
   6429392]

theorem check14 : check 10 C14 (10 ^ 6) 1202604283179 1202604285038 (10 ^ 5) (10 ^ 3) U14 Q14 = true := by
  decide +kernel

/-- Every Morse cluster with `α = 14` satisfies `E ≥ -7.1099 · N`. -/
theorem energy_ge_14 {N : ℕ} (x : Fin N → E3) :
    -(71099 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V 14 (dist (x i) (x j)) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : rexp 14 = rexp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo : ((1202604283179 : ℤ) : ℝ) / 10 ^ 6 ≤ rexp 14 := by
    rw [e]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1.le 14); norm_num
  have hhi : rexp 14 ≤ ((1202604285038 : ℤ) : ℝ) / 10 ^ 6 := by
    rw [e]; refine (pow_le_pow_left₀ (exp_pos 1).le h2.le 14).trans ?_; norm_num
  have h := energy_ge (by norm_num) hlo hhi check14 x
  have hs : C14.sum = 14219729 := by decide +kernel
  rw [hs] at h
  refine le_trans ?_ h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  nlinarith

/-! ### Controls: altered certificates that the check rejects -/

/-- Lowering `g(0)/2` from 7.464 to 6.964 (through the first coefficient) breaks the certificate. -/
example : check 6 ((C6.headD 0 - 10 ^ 6) :: C6.tail) (10 ^ 6) 403428793 403428794
    (10 ^ 5) (10 ^ 3) U6 Q6 = false := by decide +kernel

/-- With one interval missing, `[0, 1]` is not covered. -/
example : check 6 C6 (10 ^ 6) 403428793 403428794
    (10 ^ 5) (10 ^ 3) U6.dropLast Q6 = false := by decide +kernel

end Morse

#print axioms Morse.energy_ge_3
#print axioms Morse.energy_ge_6
#print axioms Morse.energy_ge_10
#print axioms Morse.energy_ge_14
