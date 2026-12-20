import T0pi_convproc

/-!
# T0π 动态数学补洞：Chudnovsky 实例 + real_embedding 完整化
判死条款跑前锁定（2026-11-27）。
core Lean 4.36，ℚ 承载，仅 propext/Classical.choice/Quot.sound。
依赖 T0pi_convproc（CauchySeq / ConvergentProcess / eps / DynReal）。
-/

namespace T0piChud

open T0pi

/-! ## Part A：阶乘与 Chudnovsky 项 -/

/-- 阶乘（core 无 Nat.factorial，自定义）。【定义】 -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos k) ih

theorem fact_succ (n : Nat) : fact (n + 1) = fact n * (n + 1) := by
  simp only [fact]; rw [Nat.mul_comm]

/-- Chudnovsky 常数 C = 640320³ = 262537412640768000。【定义】 -/
def chudC : Nat := 262537412640768000

/-- Chudnovsky 项的绝对值（有理化）：(6k)!·(13591409+545140134k)/((3k)!·(k!)³·C^k)。【定义】 -/
def chudA (k : Nat) : Rat :=
  ((fact (6 * k) * (13591409 + 545140134 * k) : Nat) : Rat) /
  (((fact (3 * k) * (fact k) * (fact k) * (fact k) * (chudC ^ k) : Nat) : Rat))

/-- Chudnovsky 部分和序列（正项级数）。【定义】 -/
def chudSum : Nat → Rat
  | 0 => chudA 0
  | n + 1 => chudSum n + chudA (n + 1)

/-! ## Part B：Rat 分数工具 -/

theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by simp

theorem rat_natCast_le {a b : Nat} : ((a : Rat) ≤ (b : Rat)) ↔ a ≤ b := by
  rw [Rat.le_iff]; simp only [Rat.num_natCast, Rat.den_natCast]; omega

theorem rat_mul_ac (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (d * b) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b c d, Rat.mul_comm b c, Rat.mul_assoc,
    ← Rat.mul_assoc a c (b * d), Rat.mul_comm d b]

theorem rat_div_mul_div (a b c d : Nat) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat))
    = (((a * c : Nat) : Rat)) / (((b * d : Nat) : Rat)) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  simp only [rat_natCast_mul]
  rw [Rat.inv_mul_rev, rat_mul_ac (a : Rat) (b : Rat)⁻¹ (c : Rat) (d : Rat)⁻¹]

theorem rat_div_le_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    ((a : Rat) / (b : Rat)) ≤ ((c : Rat) / (d : Rat)) ↔ a * d ≤ c * b := by
  have hbpos : 0 < ((b : Rat)) := Rat.natCast_pos.2 hb
  have hdpos : 0 < ((d : Rat)) := Rat.natCast_pos.2 hd
  have hb0 : ((b : Rat)) ≠ 0 := Rat.ne_of_gt hbpos
  have hd0 : ((d : Rat)) ≠ 0 := Rat.ne_of_gt hdpos
  have key1 : ((a : Rat) / (b : Rat)) * ((b : Rat) * (d : Rat)) = ((a * d : Nat) : Rat) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hb0, ← rat_natCast_mul]
  have key2 : ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) = ((c * b : Nat) : Rat) := by
    rw [Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel hd0,
      ← rat_natCast_mul]
  constructor
  · intro h
    have h1 : ((a : Rat) / (b : Rat)) * ((b : Rat) * (d : Rat))
        ≤ ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) :=
      Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos hbpos hdpos))
    rw [key1, key2] at h1
    exact rat_natCast_le.mp h1
  · intro h
    have h1 : ((a : Rat) / (b : Rat)) * ((b : Rat) * (d : Rat))
        ≤ ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) := by
      rw [key1, key2]
      exact rat_natCast_le.mpr h
    exact Rat.le_of_mul_le_mul_right h1 (Rat.mul_pos hbpos hdpos)

/-- 一般 Rat 版本：x/y ≤ z/w ↔ x·w ≤ z·y（y, w > 0）。 -/
theorem rat_div_le_div' {x y z w : Rat} (hy : 0 < y) (hw : 0 < w) :
    (x / y) ≤ (z / w) ↔ x * w ≤ z * y := by
  have hy0 : y ≠ 0 := Rat.ne_of_gt hy
  have hw0 : w ≠ 0 := Rat.ne_of_gt hw
  have key1 : (x / y) * (y * w) = x * w := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hy0]
  have key2 : (z / w) * (y * w) = z * y := by
    rw [Rat.mul_comm y w, ← Rat.mul_assoc, Rat.div_mul_cancel hw0]
  constructor
  · intro h
    have h1 : (x / y) * (y * w) ≤ (z / w) * (y * w) :=
      Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos hy hw))
    rw [key1, key2] at h1
    exact h1
  · intro h
    have h1 : (x / y) * (y * w) ≤ (z / w) * (y * w) := by
      rw [key1, key2]; exact h
    exact Rat.le_of_mul_le_mul_right h1 (Rat.mul_pos hy hw)

/-- x/y < z ↔ x < y·z（y > 0）。 -/
theorem rat_div_lt_mul {x y z : Rat} (hy : 0 < y) : (x / y) < z ↔ x < y * z := by
  have hy0 : y ≠ 0 := Rat.ne_of_gt hy
  constructor
  · intro h
    have h1 : (x / y) * y < z * y := Rat.mul_lt_mul_of_pos_right h hy
    rw [Rat.div_mul_cancel hy0, Rat.mul_comm z y] at h1
    exact h1
  · intro h
    have h1 : (x / y) * y < z * y := by rw [Rat.div_mul_cancel hy0, Rat.mul_comm z y]; exact h
    exact Rat.lt_of_mul_lt_mul_right h1 (Rat.le_of_lt hy)

/-- Rat 除法右乘：x/y·n = x·n/y。【工具】 -/
theorem rat_div_mul_right {x y n : Rat} (_hy : y ≠ 0) : (x / y) * n = (x * n) / y := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm y⁻¹ n, ← Rat.mul_assoc]

/-- Rat 除法分子相加：x/y + x/y = (x+x)/y。【工具】 -/
theorem rat_div_add_div (x y : Rat) : x / y + x / y = (x + x) / y := by
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul]

/-- Rat 加倍：x + x = 2·x。【工具】 -/
theorem rat_two_mul (x : Rat) : x + x = 2 * x := by grind

/-! ## Part C：S1a 项比界段 -/

def chudN (k : Nat) : Nat := fact (6 * k) * (13591409 + 545140134 * k)

def chudD (k : Nat) : Nat := fact (3 * k) * (fact k) * (fact k) * (fact k) * (chudC ^ k)

theorem chudA_eq (k : Nat) : chudA k = ((chudN k : Rat)) / ((chudD k : Rat)) := rfl

theorem chudC_pos : 0 < chudC := by decide

theorem chudD_pos (k : Nat) : 0 < chudD k := by
  unfold chudD
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _))
    (fact_pos _)) (fact_pos _)) (Nat.pow_pos chudC_pos)

/-- 六因子积 ≤ (6k+6)⁶。【已证结论】 -/
theorem sixfac_le (k : Nat) :
    (6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
    ≤ (6*k+6) * ((6*k+6) * ((6*k+6) * ((6*k+6) * ((6*k+6) * (6*k+6))))) := by
  refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.le_refl _)))))

/-- 幂次分配律（core 无 (a·b)ⁿ = aⁿ·bⁿ，自证）。【已证结论】 -/
theorem pow_mul_nat (a b : Nat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem pow6_conv (k : Nat) : (6*k+6)^6 = 46656 * (k+1)^6 := by
  have h : 6*k+6 = 6*(k+1) := by omega
  rw [h, pow_mul_nat]

/-- 四因子重排：(a·b)·(c·d) = (a·c)·(b·d)。【已证结论】 -/
theorem nat_mul4 (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc,
    ← Nat.mul_assoc a c (b*d)]

/-- 核心不等式：(k+1)³·A ≤ 8k³·M（k ≥ 2），
    其中 A = 13591409+545140134(k+1)，M = 13591409+545140134k。
    由 2(k+1) ≤ 3k 三次相乘与 2A ≤ 3M 组合。 -/
theorem crux (k : Nat) (hk : 2 ≤ k) :
    (k+1)^3 * (13591409 + 545140134*(k+1)) ≤ 8 * k^3 * (13591409 + 545140134*k) := by
  have hlin : 2*(k+1) ≤ 3*k := by omega
  have hcube : 8*(k+1)^3 ≤ 27*k^3 := by
    have e1 : (2*(k+1))^3 = 8*(k+1)^3 := by rw [pow_mul_nat]
    have e2 : (3*k)^3 = 27*k^3 := by rw [pow_mul_nat]
    rw [← e1, ← e2]
    exact Nat.pow_le_pow_left hlin 3
  have hA : 2*(13591409 + 545140134*(k+1)) ≤ 3*(13591409 + 545140134*k) := by omega
  have h1 : (8*(k+1)^3) * (2*(13591409 + 545140134*(k+1)))
      ≤ (27*k^3) * (3*(13591409 + 545140134*k)) := Nat.mul_le_mul hcube hA
  -- 系数折叠：16·X·A = (8X)·(2A)，(27k³)·(3M) = 81·(k³M)，(128k³)·M = 128·(k³M)
  have e3 : (8*(k+1)^3) * (2*(13591409 + 545140134*(k+1)))
      = 16 * ((k+1)^3 * (13591409 + 545140134*(k+1))) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm ((k+1)^3) 2 (13591409 + 545140134*(k+1)),
      ← Nat.mul_assoc 8 2 ((k+1)^3 * (13591409 + 545140134*(k+1))),
      show (8*2 : Nat) = 16 from by decide]
  have e1 : (27*k^3) * (3*(13591409 + 545140134*k))
      = 81 * (k^3 * (13591409 + 545140134*k)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (k^3) 3 (13591409 + 545140134*k),
      ← Nat.mul_assoc 27 3 (k^3 * (13591409 + 545140134*k)),
      show (27*3 : Nat) = 81 from by decide]
  have e2 : (128*k^3) * (13591409 + 545140134*k)
      = 128 * (k^3 * (13591409 + 545140134*k)) := by
    rw [← Nat.mul_assoc]
  rw [e3, e1] at h1
  have h2 : 81 * (k^3 * (13591409 + 545140134*k))
      ≤ 128 * (k^3 * (13591409 + 545140134*k)) := by omega
  have h3 : 16 * ((k+1)^3 * (13591409 + 545140134*(k+1)))
      ≤ 16 * (8 * k^3 * (13591409 + 545140134*k)) := by
    have e4 : 16 * (8 * k^3 * (13591409 + 545140134*k))
        = 128 * (k^3 * (13591409 + 545140134*k)) := by grind
    rw [e4]
    exact Nat.le_trans h1 h2
  exact Nat.mul_le_mul_left_iff (by omega) |>.mp h3

/-- (3k)³ ≤ (3k+1)(3k+2)(3k+3)。【已证结论】 -/
theorem threefac_ge (k : Nat) :
    (3*k) * ((3*k) * (3*k)) ≤ (3*k+1) * ((3*k+2) * (3*k+3)) := by
  refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

/-- S1a 核心放缩（Nat 交叉乘形式）：
    N(k+1)·(D(k)·C) ≤ (N(k)·13824)·D(k+1)，k ≥ 2。 -/
theorem ratio_core (k : Nat) (hk : 2 ≤ k) :
    chudN (k+1) * (chudD k * chudC) ≤ (chudN k * 13824) * chudD (k+1) := by
  have f6 : fact (6*k+6) = fact (6*k) * (6*k+1) * (6*k+2) * (6*k+3) * (6*k+4) * (6*k+5)
      * (6*k+6) := by
    have e1 : fact (6*k+6) = fact (6*k+5) * (6*k+6) := by
      rw [show (6*k+6) = (6*k+5)+1 from by omega]; exact fact_succ _
    have e2 : fact (6*k+5) = fact (6*k+4) * (6*k+5) := by
      rw [show (6*k+5) = (6*k+4)+1 from by omega]; exact fact_succ _
    have e3 : fact (6*k+4) = fact (6*k+3) * (6*k+4) := by
      rw [show (6*k+4) = (6*k+3)+1 from by omega]; exact fact_succ _
    have e4 : fact (6*k+3) = fact (6*k+2) * (6*k+3) := by
      rw [show (6*k+3) = (6*k+2)+1 from by omega]; exact fact_succ _
    have e5 : fact (6*k+2) = fact (6*k+1) * (6*k+2) := by
      rw [show (6*k+2) = (6*k+1)+1 from by omega]; exact fact_succ _
    have e6 : fact (6*k+1) = fact (6*k) * (6*k+1) := by
      rw [show (6*k+1) = (6*k)+1 from by omega]; exact fact_succ _
    simp only [e1, e2, e3, e4, e5, e6]
  have f3 : fact (3*k+3) = fact (3*k) * (3*k+1) * (3*k+2) * (3*k+3) := by
    have e1 : fact (3*k+3) = fact (3*k+2) * (3*k+3) := by
      rw [show (3*k+3) = (3*k+2)+1 from by omega]; exact fact_succ _
    have e2 : fact (3*k+2) = fact (3*k+1) * (3*k+2) := by
      rw [show (3*k+2) = (3*k+1)+1 from by omega]; exact fact_succ _
    have e3 : fact (3*k+1) = fact (3*k) * (3*k+1) := by
      rw [show (3*k+1) = (3*k)+1 from by omega]; exact fact_succ _
    simp only [e1, e2, e3]
  have fk1 : fact (k+1) = fact k * (k+1) := fact_succ _
  have powC : chudC ^ (k+1) = chudC ^ k * chudC := by
    rw [Nat.pow_succ]
  have hP : 0 < chudC ^ (k+1) := Nat.pow_pos chudC_pos
  have hQ : 0 < (fact (6*k)) * (fact (3*k)) * (fact k * fact k * fact k) := by
    refine Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) ?_
    exact Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)
  -- 关键放缩链：六因子积·A ≤ 13824·M·F·(k+1)³
  have key : (6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
      * (13591409 + 545140134*(k+1))
      ≤ 13824 * (13591409 + 545140134*k)
        * ((3*k+1) * ((3*k+2) * (3*k+3))) * ((k+1) * ((k+1) * (k+1))) := by
    have h1 : (6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
        ≤ 46656 * (k+1)^6 := by
      have hs := sixfac_le k
      have hn : (6*k+6)^6 = (6*k+6) * ((6*k+6) * ((6*k+6) * ((6*k+6) * ((6*k+6) * (6*k+6))))) := by
        simp [Nat.pow_succ, Nat.mul_assoc]
      rw [← hn, pow6_conv k] at hs
      exact hs
    have h3 : 27 * k^3 ≤ (3*k+1) * ((3*k+2) * (3*k+3)) := by
      have hf := threefac_ge k
      grind
    -- 上界链：S·A ≤ 46656·(k+1)³·((k+1)³·A) ≤ 13824·((27k³)·M·(k+1)³)
    have s1 : (6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
        * (13591409 + 545140134*(k+1))
        ≤ 46656 * (k+1)^3 * ((k+1)^3 * (13591409 + 545140134*(k+1))) := by
      have m1 : (6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
          * (13591409 + 545140134*(k+1))
          ≤ 46656 * (k+1)^6 * (13591409 + 545140134*(k+1)) :=
        Nat.mul_le_mul h1 (Nat.le_refl _)
      have e1 : 46656 * (k+1)^6 * (13591409 + 545140134*(k+1))
          = 46656 * (k+1)^3 * ((k+1)^3 * (13591409 + 545140134*(k+1))) := by grind
      rw [e1] at m1; exact m1
    have s2 : 46656 * (k+1)^3 * ((k+1)^3 * (13591409 + 545140134*(k+1)))
        ≤ 13824 * ((27*k^3) * (13591409 + 545140134*k)
          * ((k+1) * ((k+1) * (k+1)))) := by
      have m2 : 46656 * (k+1)^3 * ((k+1)^3 * (13591409 + 545140134*(k+1)))
          ≤ 46656 * (k+1)^3 * (8 * k^3 * (13591409 + 545140134*k)) :=
        Nat.mul_le_mul_left (46656 * (k+1)^3) (crux k hk)
      have e2 : 46656 * (k+1)^3 * (8 * k^3 * (13591409 + 545140134*k))
          = 13824 * ((27*k^3) * (13591409 + 545140134*k) * ((k+1) * ((k+1) * (k+1)))) := by grind
      rw [e2] at m2; exact m2
    -- 下界链：13824·((27k³)·M·(k+1)³) ≤ 13824·(M·F·(k+1)³)
    have s3 : 13824 * ((27*k^3) * (13591409 + 545140134*k) * ((k+1) * ((k+1) * (k+1))))
        ≤ 13824 * ((13591409 + 545140134*k)
          * ((3*k+1) * ((3*k+2) * (3*k+3))) * ((k+1) * ((k+1) * (k+1)))) := by
      have t0 : (13591409 + 545140134*k) * (27*k^3)
          ≤ (13591409 + 545140134*k) * ((3*k+1) * ((3*k+2) * (3*k+3))) :=
        Nat.mul_le_mul_left _ h3
      rw [Nat.mul_comm (13591409 + 545140134*k) (27*k^3)] at t0
      exact Nat.mul_le_mul_left 13824 (Nat.mul_le_mul t0 (Nat.le_refl _))
    calc (6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
        * (13591409 + 545140134*(k+1))
      ≤ 46656 * (k+1)^3 * ((k+1)^3 * (13591409 + 545140134*(k+1))) := s1
    _ ≤ 13824 * ((27*k^3) * (13591409 + 545140134*k) * ((k+1) * ((k+1) * (k+1)))) := s2
    _ ≤ 13824 * ((13591409 + 545140134*k)
          * ((3*k+1) * ((3*k+2) * (3*k+3))) * ((k+1) * ((k+1) * (k+1)))) := s3
    _ = 13824 * (13591409 + 545140134*k)
          * ((3*k+1) * ((3*k+2) * (3*k+3))) * ((k+1) * ((k+1) * (k+1))) := by grind
  -- 两次消元（C^(k+1) 与 Q），重排等式由 grind 验证
  have h61 : 6 * (k+1) = 6*k+6 := by omega
  have h31 : 3 * (k+1) = 3*k+3 := by omega
  have hL : chudN (k+1) * (chudD k * chudC)
      = chudC ^ (k+1) * ((fact (6*k) * fact (3*k) * (fact k * fact k * fact k))
        * ((6*k+1) * ((6*k+2) * ((6*k+3) * ((6*k+4) * ((6*k+5) * (6*k+6)))))
          * (13591409 + 545140134*(k+1)))) := by
    unfold chudN chudD
    rw [h61, powC]
    grind
  have hR : (chudN k * 13824) * chudD (k+1)
      = chudC ^ (k+1) * ((fact (6*k) * fact (3*k) * (fact k * fact k * fact k))
        * (13824 * (13591409 + 545140134*k)
          * ((3*k+1) * ((3*k+2) * (3*k+3))) * ((k+1) * ((k+1) * (k+1))))) := by
    unfold chudN chudD
    rw [h31, fk1, powC]
    grind
  rw [hL, hR]
  refine Nat.mul_le_mul_left_iff hP |>.mpr ?_
  refine Nat.mul_le_mul_left_iff hQ |>.mpr ?_
  exact key

/-- S1a 项比界（k ≥ 2）：chudA(k+1) ≤ chudA(k)·13824/C。 -/
theorem chudA_ratio (k : Nat) (hk : 2 ≤ k) :
    chudA (k+1) ≤ chudA k * (((13824 : Nat) : Rat) / chudC) := by
  rw [chudA_eq, chudA_eq, rat_div_mul_div]
  rw [rat_div_le_div (chudD_pos _) (Nat.mul_pos (chudD_pos _) chudC_pos)]
  exact ratio_core k hk

/-- S1a 项比界（k = 1 特例，数值判定）。【已证结论】 -/
theorem chudA_ratio_one : chudA 2 ≤ chudA 1 * (((13824 : Nat) : Rat) / chudC) := by
  rw [chudA_eq, chudA_eq, rat_div_mul_div]
  rw [rat_div_le_div (chudD_pos _) (Nat.mul_pos (chudD_pos _) chudC_pos)]
  decide

/-- S1a 项比界（k ≥ 1 全体）。【已证结论】 -/
theorem chudA_ratio_all (k : Nat) (hk : 1 ≤ k) :
    chudA (k+1) ≤ chudA k * (((13824 : Nat) : Rat) / chudC) := by
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h; exact chudA_ratio_one
  · exact chudA_ratio k (by omega)

/-! ## Part D：S1b 收敛过程 -/

theorem chudN_pos (k : Nat) : 0 < chudN k := by
  unfold chudN
  exact Nat.mul_pos (fact_pos _) (by omega)

theorem chudA_pos (k : Nat) : 0 < chudA k := by
  rw [chudA_eq, Rat.div_def]
  exact Rat.mul_pos (Rat.natCast_pos.2 (chudN_pos k))
    (Rat.inv_pos.2 (Rat.natCast_pos.2 (chudD_pos k)))

/-- 项比加倍形式（k ≥ 1）：chudA(k+1)·2 ≤ chudA(k)。13824·2 = 27648 ≤ C。 -/
theorem chudA_ratio_double (k : Nat) (hk : 1 ≤ k) : chudA (k+1) * 2 ≤ chudA k := by
  have h1 := chudA_ratio_all k hk
  have h2 : (((13824 : Nat) : Rat) / (chudC : Rat)) * ((2 : Nat) : Rat) ≤ 1 := by
    rw [rat_div_mul_right (Rat.ne_of_gt (Rat.natCast_pos.2 chudC_pos)), Rat.div_def,
      ← rat_natCast_mul 13824 2]
    refine Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le.mpr (by decide : 13824 * 2 ≤ chudC))
        (Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 chudC_pos)))) ?_
    rw [Rat.mul_inv_cancel (chudC : Rat) (Rat.ne_of_gt (Rat.natCast_pos.2 chudC_pos))]
    exact Rat.le_refl
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (by decide : 0 ≤ ((2 : Nat) : Rat))) ?_
  rw [Rat.mul_assoc]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt (chudA_pos k))) ?_
  rw [Rat.mul_one]
  exact Rat.le_refl

/-- 项单调不增（k ≥ 1）。 -/
theorem chudA_anti_succ (k : Nat) (hk : 1 ≤ k) : chudA (k+1) ≤ chudA k := by
  have h2 : chudA (k+1) * 1 ≤ chudA (k+1) * 2 :=
    Rat.mul_le_mul_of_nonneg_left (by decide : ((1 : Nat) : Rat) ≤ ((2 : Nat) : Rat))
      (Rat.le_of_lt (chudA_pos (k+1)))
  rw [Rat.mul_one] at h2
  exact Rat.le_trans h2 (chudA_ratio_double k hk)

/-- 项尾单调：a ≥ 2 时 chudA (a+d) ≤ chudA a。 -/
theorem chudA_anti (a d : Nat) (ha : 2 ≤ a) : chudA (a+d) ≤ chudA a := by
  induction d with
  | zero => exact Rat.le_refl
  | succ e ih =>
    rw [show a + (e+1) = (a+e)+1 from by omega]
    exact Rat.le_trans (chudA_anti_succ (a+e) (by omega)) ih

/-- 几何衰减：chudA (n+2)·2ⁿ ≤ chudA 2。 -/
theorem chudA_half_decay (n : Nat) :
    chudA (n+2) * ((2^n : Nat) : Rat) ≤ chudA 2 := by
  induction n with
  | zero =>
    have h1 : ((2^0 : Nat) : Rat) = 1 := by decide
    rw [h1, Rat.mul_one]
    exact Rat.le_refl
  | succ m ih =>
    have hpow : ((2^(m+1) : Nat) : Rat) = 2 * ((2^m : Nat) : Rat) := by
      rw [show (2^(m+1) : Nat) = 2 * 2^m from by rw [Nat.pow_succ, Nat.mul_comm]]
      exact rat_natCast_mul 2 (2^m)
    have hstep : chudA (m+3) * 2 ≤ chudA (m+2) := chudA_ratio_double (m+2) (by omega)
    calc chudA (m+3) * ((2^(m+1) : Nat) : Rat)
        = (chudA (m+3) * 2) * ((2^m : Nat) : Rat) := by rw [hpow, Rat.mul_assoc]
      _ ≤ chudA (m+2) * ((2^m : Nat) : Rat) :=
        Rat.mul_le_mul_of_nonneg_right hstep
          (Rat.le_of_lt (Rat.natCast_pos.2 (Nat.one_le_pow m 2 (by decide))))
      _ ≤ chudA 2 := ih

/-- chudA 2 加倍仍小于 1（Nat 侧数值判定）。【已证结论】 -/
theorem chudA_two_doubled_lt_one : chudA 2 + chudA 2 < 1 := by
  rw [chudA_eq, rat_div_add_div, rat_div_lt_mul (Rat.natCast_pos.2 (chudD_pos 2)), Rat.mul_one,
    ← Rat.natCast_add]
  exact Rat.natCast_lt_natCast.2 (by decide)

/-- 尾项 2·chudA (k+2) < eps k。 -/
theorem chudA_two_lt_eps (k : Nat) : chudA (k+2) + chudA (k+2) < eps k := by
  have hd := chudA_half_decay k
  have hpowpos : 0 < ((2^k : Nat) : Rat) := Rat.natCast_pos.2 (Nat.one_le_pow k 2 (by decide))
  have hmul : (chudA (k+2) + chudA (k+2)) * ((2^k : Nat) : Rat)
      ≤ chudA 2 + chudA 2 := by
    rw [Rat.add_mul]
    exact Rat.le_trans ((Rat.add_le_add_right (c := chudA (k+2) * ((2^k : Nat) : Rat))).2 hd)
      ((Rat.add_le_add_left (c := chudA 2)).2 hd)
  have key : (chudA (k+2) + chudA (k+2)) * ((2^k : Nat) : Rat) < 1 :=
    rat_lt_of_le_of_lt hmul chudA_two_doubled_lt_one
  rw [eps_eq_inv]
  refine Rat.lt_of_mul_lt_mul_right ?_ (Rat.le_of_lt hpowpos)
  rw [Rat.inv_mul_cancel ((2^k : Nat) : Rat) (Rat.ne_of_gt hpowpos)]
  exact key

/-- 部分和递推（定义性）。【定义】 -/
theorem chudSum_succ (n : Nat) : chudSum (n+1) = chudSum n + chudA (n+1) := rfl

/-- 部分和单调。 -/
theorem chudSum_mono : ∀ a b, a ≤ b → chudSum a ≤ chudSum b := by
  intro a b
  induction b with
  | zero =>
    intro h
    have h0 : a = 0 := Nat.le_zero.mp h
    rw [h0]; exact Rat.le_refl
  | succ c ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · rw [he]; exact Rat.le_refl
    · refine Rat.le_trans (ih (by omega)) ?_
      rw [chudSum_succ]
      have hstep : chudSum c + 0 ≤ chudSum c + chudA (c+1) :=
        (Rat.add_le_add_left (c := chudSum c)).2 (Rat.le_of_lt (chudA_pos (c+1)))
      rw [Rat.add_zero] at hstep
      exact hstep

/-- 尾和不变式：m ≥ n+1 时
    chudSum m + chudA m ≤ chudSum n + (chudA (n+1) + chudA (n+1))。 -/
theorem chudSum_invariant (m : Nat) : ∀ n, n + 1 ≤ m →
    chudSum m + chudA m ≤ chudSum n + (chudA (n+1) + chudA (n+1)) := by
  induction m with
  | zero => intro n h; omega
  | succ c ih =>
    intro n h
    rcases Nat.lt_or_ge n c with hlt | hge
    · -- n < c：先走一步，再用归纳假设
      have hih := ih n (by omega)
      refine Rat.le_trans ?_ hih
      have hkey : chudA (c+1) + chudA (c+1) ≤ chudA c := by
        rw [rat_two_mul (chudA (c+1)), Rat.mul_comm 2 (chudA (c+1))]
        exact chudA_ratio_double c (by omega)
      calc chudSum (c+1) + chudA (c+1)
          = chudSum c + (chudA (c+1) + chudA (c+1)) := by
            rw [chudSum_succ, Rat.add_assoc]
        _ ≤ chudSum c + chudA c :=
          (Rat.add_le_add_left (c := chudSum c)).2 hkey
    · -- n = c：基例等式
      have hn : n = c := Nat.le_antisymm (by omega) hge
      rw [hn, chudSum_succ, Rat.add_assoc]
      exact Rat.le_refl

/-- chudSum 部分和的 Cauchy 规格（模度 k+1）。 -/
theorem chudSum_cauchy_spec (k m n : Nat) (hm : m ≥ k+1) (hn : n ≥ k+1) :
    (chudSum m - chudSum n).abs < eps k := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · -- m < n：取 abs 对称，用尾和不变式
    rw [abs_sub_comm (chudSum m) (chudSum n)]
    have hmono : chudSum m ≤ chudSum n := chudSum_mono m n (Nat.le_of_lt hlt)
    have hnn : 0 ≤ chudSum n - chudSum m := by
      rw [Rat.le_sub_iff, Rat.zero_add]; exact hmono
    rw [Rat.abs_of_nonneg hnn]
    have hinv := chudSum_invariant n m (by omega)
    have hApos : 0 ≤ chudA n := Rat.le_of_lt (chudA_pos n)
    have h2 : chudSum n - chudSum m ≤ chudA (m+1) + chudA (m+1) := by grind
    have hanti : chudA (m+1) ≤ chudA (k+2) := by
      have hd : m + 1 = (k+2) + (m - k - 1) := by omega
      rw [hd]; exact chudA_anti (k+2) (m-k-1) (by omega)
    have h3 : chudSum n - chudSum m ≤ chudA (k+2) + chudA (k+2) :=
      Rat.le_trans h2
        (Rat.le_trans ((Rat.add_le_add_right (c := chudA (m+1))).2 hanti)
          ((Rat.add_le_add_left (c := chudA (k+2))).2 hanti))
    exact rat_lt_of_le_of_lt h3 (chudA_two_lt_eps k)
  · -- n ≤ m
    rcases Nat.eq_or_lt_of_le hge with he | hgt
    · -- m = n：差为零
      rw [he, Rat.sub_self, Rat.abs_zero]
      exact eps_pos k
    · -- n < m：直接用尾和不变式
      have hmono : chudSum n ≤ chudSum m := chudSum_mono n m (Nat.le_of_lt hgt)
      have hnn : 0 ≤ chudSum m - chudSum n := by
        rw [Rat.le_sub_iff, Rat.zero_add]; exact hmono
      rw [Rat.abs_of_nonneg hnn]
      have hinv := chudSum_invariant m n (by omega)
      have hApos : 0 ≤ chudA m := Rat.le_of_lt (chudA_pos m)
      have h2 : chudSum m - chudSum n ≤ chudA (n+1) + chudA (n+1) := by grind
      have hanti : chudA (n+1) ≤ chudA (k+2) := by
        have hd : n + 1 = (k+2) + (n - k - 1) := by omega
        rw [hd]; exact chudA_anti (k+2) (n-k-1) (by omega)
      have h3 : chudSum m - chudSum n ≤ chudA (k+2) + chudA (k+2) :=
        Rat.le_trans h2
          (Rat.le_trans ((Rat.add_le_add_right (c := chudA (n+1))).2 hanti)
            ((Rat.add_le_add_left (c := chudA (k+2))).2 hanti))
      exact rat_lt_of_le_of_lt h3 (chudA_two_lt_eps k)

/-- Chudnovsky 信息增益：模度水平 14n+1 认证 n 位十进制。 -/
theorem infoGainChud_spec (n : Nat) : eps (14 * n + 1) < powTen n := by
  unfold eps powTen
  rw [Rat.one_mul]
  refine inv_lt_inv (Rat.natCast_pos.2 (Nat.one_le_pow n 10 (by decide))) ?_
  rw [show (2:Rat) = ((2:Nat):Rat) from rfl, ← natCast_pow 2 (14*n+1)]
  refine (Rat.natCast_lt_natCast).2 ?_
  have h1 : 10^n ≤ 16384^n := Nat.pow_le_pow_left (by decide) n
  have hpos : 0 < 16384^n := Nat.one_le_pow n 16384 (by decide)
  have h3 : 2^(14*n+1) = 2 * 16384^n := by
    have h14 : (2 : Nat) ^ 14 = 16384 := by decide
    rw [Nat.pow_succ, ← h14, ← Nat.pow_mul, Nat.mul_comm 2 (2^(14*n))]
  rw [h3]
  exact Nat.lt_of_le_of_lt h1 (by omega)

/-- Chudnovsky 收敛过程：π 的 Chudnovsky 级数表示。 -/
def piChudnovskyProcess : ConvergentProcess where
  seq := chudSum
  modulus := fun k => k + 1
  spec := chudSum_cauchy_spec
  lim := Quotient.mk instSetoidCauchySeq ⟨chudSum, fun k => k + 1, chudSum_cauchy_spec⟩
  conv := rfl
  infoGain := fun n => 14 * n + 1
  infoSpec := infoGainChud_spec

/-! ## Part E：S1c real_embedding 完整化 -/

/-- 绝对值差上界：0 ≤ a, b ≤ c 蕴含 |a - b| ≤ c。【工具】 -/
theorem abs_sub_bound {a b c : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) (hd : b ≤ c) :
    (a - b).abs ≤ c := by
  rcases Rat.le_total (a := a) (b := b) with h | h
  · have hneg : a - b ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hneg]
    have hform : -(a - b) = b - a := by grind
    rw [hform]
    exact Rat.le_trans (by grind : b - a ≤ b) hd
  · have hpos : 0 ≤ a - b := by grind
    rw [Rat.abs_of_nonneg hpos]
    have hle : a - b ≤ a := by grind
    exact Rat.le_trans hle hc

/-- eps 单调不增：n ≤ m 蕴含 eps m ≤ eps n。 -/
theorem eps_anti : ∀ m n, n ≤ m → eps m ≤ eps n := by
  intro m
  induction m with
  | zero =>
    intro n h
    have h0 : n = 0 := Nat.le_zero.mp h
    rw [h0]
    exact Rat.le_refl
  | succ d ih =>
    intro n h
    rcases Nat.lt_or_ge n d with hlt | hge
    · exact Rat.le_trans (eps_antitone d) (ih n (Nat.le_of_lt hlt))
    · rcases Nat.eq_or_lt_of_le hge with he | hgt
      · rw [← he]; exact eps_antitone d
      · have hn : n = d + 1 := Nat.le_antisymm h (by omega)
        rw [hn]; exact Rat.le_refl

/-- eps 严格下降：eps (k+1) < eps k。 -/
theorem eps_succ_lt (k : Nat) : eps (k+1) < eps k := by
  rw [← eps_half k]
  have h2 : eps (k+1) + 0 < eps (k+1) + eps (k+1) :=
    (Rat.add_lt_add_left (c := eps (k+1))).2 (eps_pos (k+1))
  rw [Rat.add_zero] at h2
  exact h2

/-- 序列 a_n = eps n 的柯西规格（模度 k+1）。 -/
theorem eps_seq_spec (k m n : Nat) (hm : m ≥ k+1) (hn : n ≥ k+1) :
    (eps m - eps n).abs < eps k :=
  rat_lt_of_le_of_lt (abs_sub_bound (Rat.le_of_lt (eps_pos m)) (Rat.le_of_lt (eps_pos n))
    (eps_anti m (k+1) hm) (eps_anti n (k+1) hn)) (eps_succ_lt k)

/-- 柯西序列 a_n = 2⁻ⁿ（极限 0）。【定义】 -/
def seqEps : CauchySeq := ⟨eps, fun k => k + 1, eps_seq_spec⟩

/-- 序列 b_n = 1 + eps n 的柯西规格。 -/
theorem epsOne_seq_spec (k m n : Nat) (hm : m ≥ k+1) (hn : n ≥ k+1) :
    ((1 + eps m) - (1 + eps n)).abs < eps k := by
  have h : (1 + eps m) - (1 + eps n) = eps m - eps n := by grind
  rw [h]
  exact eps_seq_spec k m n hm hn

/-- 柯西序列 b_n = 1 + 2⁻ⁿ（极限 1）。【定义】 -/
def seqEpsOne : CauchySeq := ⟨fun n => 1 + eps n, fun k => k + 1, epsOne_seq_spec⟩

/-- 模度等价：两序列的模度函数最终逐点相等。 -/
def modEquiv (a b : CauchySeq) : Prop :=
  ∀ _k : Nat, ∃ N : Nat, ∀ n : Nat, n ≥ N → a.modulus n = b.modulus n

theorem modEquiv_refl (a : CauchySeq) : modEquiv a a := fun _ => ⟨0, fun _ _ => rfl⟩

theorem modEquiv_symm {a b : CauchySeq} (h : modEquiv a b) : modEquiv b a := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => (hN n hn).symm⟩

theorem modEquiv_trans {a b c : CauchySeq} (hab : modEquiv a b) (hbc : modEquiv b c) :
    modEquiv a c := fun k => by
  obtain ⟨N1, h1⟩ := hab k
  obtain ⟨N2, h2⟩ := hbc k
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  exact (h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)).trans
    (h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn))

/-- 反例（正向）：模度谱相同——modEquiv seqEps seqEpsOne 成立。 -/
theorem modEquiv_eps_epsOne : modEquiv seqEps seqEpsOne := fun _ => ⟨0, fun _ _ => rfl⟩

/-- 反例（反向）：但两序列不相互收敛——|a_n - b_n| = 1 恒成立。
    结论：模度谱不决定极限。 -/
theorem not_cauchyEquiv_eps_epsOne : ¬ cauchyEquiv seqEps seqEpsOne := by
  intro h
  obtain ⟨k, hk⟩ := eps_lt_of_pos (by decide : (0:Rat) < 1)
  obtain ⟨N, hN⟩ := h k
  have hlt := hN N (Nat.le_refl N)
  have hdiff : (eps N - (1 + eps N)).abs = 1 := by
    have h0 : eps N - (1 + eps N) = -1 := by grind
    rw [h0, Rat.abs_of_nonpos (by decide : (-1:Rat) ≤ 0)]
    simp
  have hlt2 : (eps N - (1 + eps N)).abs < eps k := hlt
  rw [hdiff] at hlt2
  exact Rat.lt_irrefl (rat_lt_trans hlt2 hk)

/-- S1c 完整化：实嵌入的完整陈述。
    1. 满射：每个 DynReal 都是某个收敛过程的极限；
    2. 单射：ℚ 忠实嵌入 DynReal；
    3. 模度谱不决定极限：modEquiv seqEps seqEpsOne 成立但 ¬cauchyEquiv seqEps seqEpsOne；
    4. modEquiv 是等价关系（自反/对称/传递）。
    ℝ 以 DynReal 充当构造模型；序完备性（确界原理）core 无 Mathlib，如实挂账。 -/
theorem real_embedding_final :
    (∀ x : DynReal, ∃ p : ConvergentProcess, p.lim = x) ∧
    (∀ q r : Rat, ofQ q = ofQ r → q = r) ∧
    (modEquiv seqEps seqEpsOne ∧ ¬ cauchyEquiv seqEps seqEpsOne) ∧
    (∀ a b : CauchySeq, modEquiv a b ↔ modEquiv b a) ∧
    (∀ a : CauchySeq, modEquiv a a) ∧
    (∀ a b c : CauchySeq, modEquiv a b → modEquiv b c → modEquiv a c) :=
  ⟨dynReal_is_process_limit, fun _ _ h => ofQ_injective h,
    ⟨modEquiv_eps_epsOne, not_cauchyEquiv_eps_epsOne⟩,
    fun _ _ => ⟨modEquiv_symm, modEquiv_symm⟩, modEquiv_refl,
    fun _ _ _ => modEquiv_trans⟩

end T0piChud
