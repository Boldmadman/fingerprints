/-!
# T0π 动态数学形式化：ConvergentProcess 与 DynReal

对一份「动态数学」草案的落地实现。

环境：Lean 4.36 core，无 Mathlib。core 无 `Real`，故按草案的实质自建
Cauchy 完备化 `DynReal`（动态模度实数）作为 ℝ 的替身——这本身就是
`real_embedding : ℝ ≃ DynModuloConvergence` 草案的可实现部分。

可信级别：【已证结论】= 零 sorry 定理；= 自建定义与构造；
剩余洞在文件末尾如实挂账。

状态：施工中（Part 1：基础层）
-/

namespace T0pi

/-! ## 0. 有理数序与绝对值的基本引理（core 缺失的补齐层） -/

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have h3 : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro h
    rw [← h] at hbc
    have h' : a = b := Rat.le_antisymm (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
    rw [h'] at hbc
    exact Rat.lt_irrefl hbc
  exact (Rat.lt_iff_le_and_ne).2 ⟨h3, hne⟩

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h3 : a ≤ c := Rat.le_trans hab (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro h
    rw [← h] at hbc
    have hab' : a = b := Rat.le_antisymm hab (Rat.le_of_lt hbc)
    rw [hab'] at hbc
    exact Rat.lt_irrefl hbc
  exact (Rat.lt_iff_le_and_ne).2 ⟨h3, hne⟩

/-- x ≤ x + y 当 0 ≤ y。【已证结论】 -/
theorem le_add_of_nonneg_right (x y : Rat) (hy : 0 ≤ y) : x ≤ x + y := by
  have h := (Rat.add_le_add_left (c := x)).2 hy
  rw [Rat.add_zero] at h
  exact h

/-- x + (y - z) = (x + y) - z。【已证结论】 -/
theorem add_sub_left (x y z : Rat) : x + (y - z) = (x + y) - z := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]

/-- 三角不等式：|a + b| ≤ |a| + |b|。【已证结论】 -/
theorem abs_add (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  rcases Rat.nonneg_total a with ha | ha
  · rcases Rat.nonneg_total b with hb | hb
    · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb,
        Rat.abs_of_nonneg (Rat.add_nonneg ha hb)]
      exact Rat.le_refl
    · have hb0 : b ≤ 0 := by
        have h := Rat.neg_le_neg hb
        rw [Rat.neg_neg, Rat.neg_zero] at h
        exact h
      rcases Rat.le_total (a := a + b) (b := 0) with hsum | hsum
      · rw [Rat.abs_of_nonpos hsum, Rat.neg_add, Rat.abs_of_nonneg ha,
          Rat.abs_of_nonpos hb0]
        exact (Rat.add_le_add_right (c := -b)).2
          (Rat.le_trans (by
            have h := Rat.neg_le_neg ha
            rw [Rat.neg_zero] at h
            exact h) ha)
      · rw [Rat.abs_of_nonneg hsum, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb0]
        exact (Rat.add_le_add_left (c := a)).2
          (Rat.le_trans hb0 (by
            have h := Rat.neg_le_neg hb0
            rw [Rat.neg_zero] at h
            exact h))
  · rcases Rat.nonneg_total b with hb | hb
    · have ha0 : a ≤ 0 := by
        have h := Rat.neg_le_neg ha
        rw [Rat.neg_neg, Rat.neg_zero] at h
        exact h
      rcases Rat.le_total (a := a + b) (b := 0) with hsum | hsum
      · rw [Rat.abs_of_nonpos hsum, Rat.neg_add, Rat.abs_of_nonpos ha0,
          Rat.abs_of_nonneg hb]
        exact (Rat.add_le_add_left (c := -a)).2
          (Rat.le_trans (by
            have h := Rat.neg_le_neg hb
            rw [Rat.neg_zero] at h
            exact h) hb)
      · rw [Rat.abs_of_nonneg hsum, Rat.abs_of_nonpos ha0, Rat.abs_of_nonneg hb]
        exact (Rat.add_le_add_right (c := b)).2
          (Rat.le_trans ha0 (by
            have h := Rat.neg_le_neg ha0
            rw [Rat.neg_zero] at h
            exact h))
    · have ha0 : a ≤ 0 := by
        have h := Rat.neg_le_neg ha
        rw [Rat.neg_neg, Rat.neg_zero] at h
        exact h
      have hb0 : b ≤ 0 := by
        have h := Rat.neg_le_neg hb
        rw [Rat.neg_neg, Rat.neg_zero] at h
        exact h
      have hsum : a + b ≤ 0 := by
        have h : 0 ≤ -a + -b := Rat.add_nonneg ha hb
        rw [← Rat.neg_add] at h
        have h' := Rat.neg_le_neg h
        rw [Rat.neg_neg, Rat.neg_zero] at h'
        exact h'
      rw [Rat.abs_of_nonpos hsum, Rat.neg_add, Rat.abs_of_nonpos ha0,
        Rat.abs_of_nonpos hb0]
      exact Rat.le_refl

/-- 对称性：|a - b| = |b - a|。【已证结论】 -/
theorem abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  rw [← Rat.neg_sub, Rat.abs_neg]

/-- 减法三角不等式：|a - c| ≤ |a - b| + |b - c|。【已证结论】 -/
theorem abs_sub_triangle (a b c : Rat) :
    (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h : a - c = (a - b) + (b - c) := by
    rw [add_sub_left, Rat.sub_add_cancel]
  rw [h]
  exact abs_add _ _

/-- -x = 0 → x = 0。【已证结论】 -/
theorem neg_eq_zero' {x : Rat} (h : -x = 0) : x = 0 := by
  have h1 : x = -(-x) := (Rat.neg_neg x).symm
  rw [h1, h, Rat.neg_zero]

/-- 非零有理数的绝对值正。【已证结论】 -/
theorem abs_pos_of_ne {x : Rat} (hx : x ≠ 0) : 0 < x.abs := by
  rcases Rat.nonneg_total x with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.lt_of_le_of_ne h (fun h' => hx h'.symm)
  · rw [Rat.abs_of_nonpos (by
      have h' := Rat.neg_le_neg h
      rw [Rat.neg_neg, Rat.neg_zero] at h'
      exact h')]
    exact Rat.lt_of_le_of_ne h (fun h' => hx (neg_eq_zero' h'.symm))

/-- q - r = 0 → q = r。【已证结论】 -/
theorem sub_eq_zero {q r : Rat} (h : q - r = 0) : q = r := by
  have h1 : (q - r) + r = q := Rat.sub_add_cancel
  rw [h, Rat.zero_add] at h1
  exact h1.symm

/-! ## 1. 精度函数 eps：第 k 级阈值 1/2^k  -/

/-- Nat cast 对加法的兼容。【已证结论】 -/
theorem natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  simp [Rat.add_def']

theorem two_pos : (0 : Rat) < 2 := (Rat.natCast_pos (a := 2)).2 (by omega)
theorem one_pos : (0 : Rat) < 1 := (Rat.natCast_pos (a := 1)).2 (by omega)
theorem one_nonneg : (0 : Rat) ≤ 1 := Rat.le_of_lt one_pos
theorem two_ne_zero : (2 : Rat) ≠ 0 := Rat.ne_of_gt two_pos

/-- x/2 + x/2 = x。【已证结论】 -/
theorem div2_add_div2 (x : Rat) : x / 2 + x / 2 = x := by
  have h11 : (1 : Rat) + 1 = 2 := by
    have h : mkRat 2 1 = 2 := by rfl
    simp [Rat.add_def']; exact h
  have hsum : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
    have e1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = (2 : Rat)⁻¹ * 1 + (2 : Rat)⁻¹ * 1 := by
      rw [Rat.mul_one]
    rw [e1, ← Rat.mul_add, h11, Rat.mul_comm, Rat.mul_inv_cancel ((2 : Rat)) two_ne_zero]
  rw [Rat.div_def, ← Rat.mul_add, hsum, Rat.mul_one]

/-- 精度阈值：eps k = 1 / 2^k。用乘法定义避开除法正规化的坑。 -/
def eps (k : Nat) : Rat := (1 : Rat) * (2 ^ k)⁻¹

theorem eps_pos (k : Nat) : 0 < eps k := by
  unfold eps
  exact Rat.mul_pos one_pos (Rat.inv_pos.2 (Rat.pow_pos two_pos))

theorem eps_succ (k : Nat) : eps (k + 1) = eps k / 2 := by
  unfold eps
  rw [Rat.pow_succ, Rat.inv_mul_rev,
    Rat.mul_comm (2 : Rat)⁻¹ ((2 : Rat) ^ k)⁻¹, ← Rat.mul_assoc, Rat.one_mul,
    ← Rat.div_def]

/-- 半步阈值的折半恒等式：eps(k+1) + eps(k+1) = eps k。【已证结论】 -/
theorem eps_half (k : Nat) : eps (k + 1) + eps (k + 1) = eps k := by
  rw [eps_succ]
  exact div2_add_div2 _

theorem eps_antitone (k : Nat) : eps (k + 1) ≤ eps k := by
  have h1 : eps (k + 1) ≤ eps (k + 1) + eps (k + 1) :=
    le_add_of_nonneg_right _ _ (Rat.le_of_lt (eps_pos (k + 1)))
  rw [eps_half k] at h1
  exact h1

/-- 2^k ≥ k+1（自然数，归纳）。【已证结论】 -/
theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    have h3 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    omega

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hX : 1 ≤ 2 ^ m := by
      have := two_pow_ge_succ m
      omega
    have h3 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    omega

/-- 1/b ≤ 1/a 当 0 < a ≤ b。【已证结论】 -/
theorem inv_antitone {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  rcases Rat.le_iff_lt_or_eq.1 hab with hlt | heq
  · have hbpos : 0 < b := rat_lt_trans ha hlt
    have hpos : 0 < a * b := Rat.mul_pos ha hbpos
    have hnz : a * b ≠ 0 := Rat.ne_of_gt hpos
    have key1 : a * b * b⁻¹ = a := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel b (Rat.ne_of_gt hbpos), Rat.mul_one]
    have key2 : a * b * a⁻¹ = b := by
      rw [Rat.mul_comm a b, Rat.mul_assoc, Rat.mul_inv_cancel a (Rat.ne_of_gt ha),
        Rat.mul_one]
    exact Rat.le_of_mul_le_mul_left (c := a * b)
      (by rw [key1, key2]; exact Rat.le_of_lt hlt) hpos
  · rw [heq]
    exact Rat.le_refl

/-! ### Nat cast 到 Rat 的兼容引理 -/

theorem natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  simp [Rat.mul_def']

theorem natCast_pow_two (k : Nat) : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Rat.pow_succ, natCast_mul, ih]
    rfl

/-- 阿基米德式引理：0 < x 时存在 n 使 1 < x·n。【已证结论】 -/
theorem exists_mul_gt_one {x : Rat} (hx : 0 < x) : ∃ n : Nat, 1 < x * (n : Rat) := by
  refine ⟨x.den + 1, ?_⟩
  have hxEq : x = ((x.num : Rat)) / ((x.den : Rat)) := by
    rw [← Rat.mkRat_eq_div]
    exact (Rat.mkRat_self x).symm
  have hnz : ((x.den : Rat)) ≠ 0 :=
    Rat.ne_of_gt ((Rat.natCast_pos).2 x.den_pos)
  have h1 : x * ((x.den : Rat)) = ((x.num : Rat)) := by
    have h2 : ((x.num : Rat)) / ((x.den : Rat)) * ((x.den : Rat)) = ((x.num : Rat)) :=
      Rat.div_mul_cancel hnz
    exact (congrArg (fun y : Rat => y * ((x.den : Rat))) hxEq).trans h2
  have hnum1 : 0 ≤ x.num := (Rat.num_nonneg).2 (Rat.le_of_lt hx)
  have hnum2 : x.num ≠ 0 := fun h => Rat.ne_of_gt hx (Rat.num_eq_zero.1 h)
  have h2 : (1 : Rat) ≤ ((x.num : Rat)) :=
    (Rat.intCast_le_intCast).2 (show (1 : Int) ≤ x.num by omega)
  have h3 : x * (((x.den + 1 : Nat)) : Rat) = ((x.num : Rat)) + x := by
    rw [natCast_add, Rat.mul_add, h1,
      show (((1 : Nat)) : Rat) = 1 from rfl, Rat.mul_one]
  rw [h3]
  exact rat_lt_of_le_of_lt (by rw [Rat.add_zero]; exact h2)
    ((Rat.add_lt_add_left (c := ((x.num : Rat)))).2 hx)

/-- 精度阈值任意小：0 < x 时存在 k 使 eps k < x。【已证结论】 -/
theorem eps_lt_of_pos {x : Rat} (hx : 0 < x) : ∃ k, eps k < x := by
  obtain ⟨n, hn⟩ := exists_mul_gt_one hx
  have hn0 : n ≠ 0 := by
    intro h
    subst h
    have hz : x * ((0 : Nat) : Rat) = (0 : Rat) := Rat.mul_zero x
    rw [hz] at hn
    exact absurd hn (Rat.not_lt.2 (Rat.le_refl))
  have hn1 : 0 < (n : Rat) := (Rat.natCast_pos).2 (Nat.pos_of_ne_zero hn0)
  refine ⟨n, ?_⟩
  have hlt : 1 / ((n : Nat) : Rat) < x := (Rat.div_lt_iff (hb := hn1)).2 hn
  have hle : (n : Rat) ≤ (2 : Rat) ^ n := by
    rw [← natCast_pow_two]
    exact Rat.natCast_le_natCast.2 (nat_le_two_pow n)
  have hinv := inv_antitone hn1 hle
  have hstep : eps n ≤ 1 / ((n : Nat) : Rat) := by
    unfold eps
    calc (1 : Rat) * ((2 : Rat) ^ n)⁻¹ ≤ (1 : Rat) * (n : Rat)⁻¹ :=
      Rat.mul_le_mul_of_nonneg_left hinv one_nonneg
    _ = 1 / (n : Rat) := by rw [← Rat.div_def]
  exact rat_lt_of_le_of_lt hstep hlt

/-! ## 2. 有理数级数部分和 -/

/-- 部分和：ratSum f n = Σ_{i<n} f i。 -/
def ratSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => ratSum f n + f n

theorem ratSum_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) (n : Nat) :
    0 ≤ ratSum f n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih => exact Rat.add_nonneg ih (hf m)

theorem ratSum_mono {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) {n m : Nat} (h : n ≤ m) :
    ratSum f n ≤ ratSum f m := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact Rat.le_refl
  | succ m ih =>
    by_cases h0 : n = m + 1
    · subst h0
      exact Rat.le_refl
    · have hnm : n ≤ m := by omega
      exact Rat.le_trans (ih hnm) (le_add_of_nonneg_right _ _ (hf m))

/-! ## 3. Cauchy 序列与动态模度实数 DynReal  -/

/-- 柯西序列：有理数序列 + 显式模度 + 收敛证明。
    对应草案 ConvergentProcess 的（序列, 模度, 收敛证明）三要素。 -/
structure CauchySeq where
  seq : Nat → Rat
  modulus : Nat → Nat
  spec : ∀ k m n, m ≥ modulus k → n ≥ modulus k → (seq m - seq n).abs < eps k

/-- 逐项界：|seq n| ≤ |seq 0| + Σ_{i<n} |Δ_i|。【已证结论】 -/
theorem cauchy_key (c : CauchySeq) (n : Nat) : (c.seq n).abs ≤ (c.seq 0).abs +
    ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) n := by
  induction n with
  | zero =>
    have h0 : ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) 0 = 0 := rfl
    rw [h0, Rat.add_zero]
    exact Rat.le_refl
  | succ m ih =>
    have hEq : c.seq m + (c.seq (m + 1) - c.seq m) = c.seq (m + 1) := by
      rw [add_sub_left, Rat.add_comm, Rat.add_sub_cancel]
    calc (c.seq (m + 1)).abs
        = (c.seq m + (c.seq (m + 1) - c.seq m)).abs := by rw [hEq]
      _ ≤ (c.seq m).abs + (c.seq (m + 1) - c.seq m).abs := abs_add _ _
      _ ≤ ((c.seq 0).abs +
          ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) m) +
          (c.seq (m + 1) - c.seq m).abs :=
          (Rat.add_le_add_right
            (c := ((c.seq (m + 1) - c.seq m)).abs)).2 ih
      _ = (c.seq 0).abs +
          ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (m + 1) := by
          rw [ratSum, Rat.add_assoc]

/-- 有界性：柯西序列在有限前缀 |n ≤ N| 上绝对值有公共界。
    对应草案「有界性引理」。【已证结论】 -/
theorem cauchy_bounded (c : CauchySeq) (N : Nat) :
    ∃ B, 0 ≤ B ∧ ∀ n, n ≤ N → (c.seq n).abs ≤ B := by
  have hgpos : ∀ i : Nat, 0 ≤ (c.seq (i + 1) - c.seq i).abs :=
    fun i => Rat.abs_nonneg
  refine ⟨(c.seq 0).abs +
    ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) N + 1, ?_, ?_⟩
  · have h1 : 0 ≤ (c.seq 0).abs +
      ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) N :=
      Rat.add_nonneg Rat.abs_nonneg (ratSum_nonneg hgpos N)
    exact Rat.add_nonneg h1 (Rat.le_of_lt one_pos)
  · intro n hn
    have h2 : ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) n ≤
        ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) N :=
      ratSum_mono hgpos hn
    calc (c.seq n).abs ≤ (c.seq 0).abs +
        ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) n := cauchy_key c n
      _ ≤ (c.seq 0).abs +
          ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) N :=
        (Rat.add_le_add_left (c := (c.seq 0).abs)).2 h2
      _ ≤ (c.seq 0).abs +
          ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) N + 1 :=
        le_add_of_nonneg_right _ 1 one_nonneg

/-- 两个柯西序列相互收敛（同一极限）。 -/
def cauchyEquiv (a b : CauchySeq) : Prop :=
  ∀ k, ∃ N, ∀ n, n ≥ N → (a.seq n - b.seq n).abs < eps k

theorem cauchyEquiv_refl (a : CauchySeq) : cauchyEquiv a a :=
  fun k => ⟨a.modulus k, fun n hn => by
    have h := a.spec k n n hn hn
    rw [Rat.sub_self, Rat.abs_zero] at h ⊢
    exact h⟩

theorem cauchyEquiv_symm {a b : CauchySeq} (h : cauchyEquiv a b) : cauchyEquiv b a :=
  fun k => by
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => by rw [abs_sub_comm]; exact hN n hn⟩

theorem cauchyEquiv_trans {a b c : CauchySeq} (hab : cauchyEquiv a b)
    (hbc : cauchyEquiv b c) : cauchyEquiv a c := by
  intro k
  obtain ⟨Na, hNa⟩ := hab (k + 1)
  obtain ⟨Nb, hNb⟩ := hbc (k + 1)
  refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
  have ha := hNa n (Nat.le_trans (Nat.le_max_left Na Nb) hn)
  have hb := hNb n (Nat.le_trans (Nat.le_max_right Na Nb) hn)
  have h1 : (a.seq n - c.seq n).abs ≤
      (a.seq n - b.seq n).abs + (b.seq n - c.seq n).abs := abs_sub_triangle _ _ _
  have h2a : (a.seq n - b.seq n).abs + (b.seq n - c.seq n).abs
      < eps (k + 1) + (b.seq n - c.seq n).abs :=
    (Rat.add_lt_add_right (c := (b.seq n - c.seq n).abs)).2 ha
  have h2b : eps (k + 1) + (b.seq n - c.seq n).abs
      < eps (k + 1) + eps (k + 1) :=
    (Rat.add_lt_add_left (c := eps (k + 1))).2 hb
  have h2 := rat_lt_trans h2a h2b
  rw [eps_half k] at h2
  exact rat_lt_of_le_of_lt h1 h2

instance instSetoidCauchySeq : Setoid CauchySeq :=
  ⟨cauchyEquiv, ⟨cauchyEquiv_refl, cauchyEquiv_symm,
    fun h h' => cauchyEquiv_trans h h'⟩⟩

/-- 动态模度实数：柯西序列模「相互收敛」的商。
    即草案的 DynModuloConvergence。 -/
abbrev DynReal := Quotient instSetoidCauchySeq

/-- 常值序列：有理数 q 的嵌入代表元。 -/
def constSeq (q : Rat) : CauchySeq :=
  ⟨fun _ => q, fun _ => 0, fun k m n _ _ => by
    rw [Rat.sub_self, Rat.abs_zero]
    exact eps_pos k⟩

/-- 有理数嵌入 DynReal。 -/
def ofQ (q : Rat) : DynReal := Quotient.mk instSetoidCauchySeq (constSeq q)

/-- 嵌入是单射：ℚ 忠实地住进 DynReal。【已证结论】 -/
theorem ofQ_injective {q r : Rat} (h : ofQ q = ofQ r) : q = r := by
  refine Classical.byContradiction fun hne => ?_
  have hsub : q - r ≠ 0 := fun h0 => hne (sub_eq_zero h0)
  have hpos : 0 < (q - r).abs := abs_pos_of_ne hsub
  obtain ⟨k, hk⟩ := eps_lt_of_pos hpos
  have h' : Quotient.mk instSetoidCauchySeq (constSeq q)
      = Quotient.mk instSetoidCauchySeq (constSeq r) := h
  have hequiv : cauchyEquiv (constSeq q) (constSeq r) := Quotient.exact h'
  obtain ⟨N, hN⟩ := hequiv k
  have hlt : (q - r).abs < eps k := hN N (Nat.le_refl N)
  exact absurd (rat_lt_trans hk hlt) (Rat.lt_irrefl (a := eps k))

/-! ## 4. 微引理补充层 【已证结论】 -/

/-- a < b ≤ c → a < c。【已证结论】 -/
theorem lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine (Rat.lt_iff_le_and_ne).2 ⟨Rat.le_trans (Rat.le_of_lt h1) h2, ?_⟩
  intro h
  rw [← h] at h2
  exact Rat.lt_irrefl (rat_lt_of_le_of_lt h2 h1)

/-- 两侧加法单调：a ≤ c → b ≤ d → a + b ≤ c + d。【已证结论】 -/
theorem add_le_add_both {a b c d : Rat} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d := by
  exact Rat.le_trans ((Rat.add_le_add_right (c := b)).2 h1)
    ((Rat.add_le_add_left (c := c)).2 h2)

/-- y ≤ x + y 当 0 ≤ x。【已证结论】 -/
theorem le_add_of_nonneg_left (x y : Rat) (hx : 0 ≤ x) : y ≤ x + y := by
  have h := le_add_of_nonneg_right y x hx
  rwa [Rat.add_comm] at h

/-- 旋转律：(a + b) + c = b + (a + c)。【已证结论】 -/
theorem add_rotate (a b c : Rat) : (a + b) + c = b + (a + c) := by
  rw [← Rat.add_assoc b a c, Rat.add_comm b a]

/-- 分配律（减法版）：a * (b - c) = a * b - a * c。【已证结论】 -/
theorem mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

/-- (x - y) + (y - z) = x - z。【已证结论】 -/
theorem sub_add_sub_cancel (x y z : Rat) : (x - y) + (y - z) = x - z := by
  calc (x - y) + (y - z) = (x + -y) + (y + -z) := by
        rw [Rat.sub_eq_add_neg x y, Rat.sub_eq_add_neg y z]
    _ = ((x + -y) + y) + -z := (Rat.add_assoc (x + -y) y (-z)).symm
    _ = (x + (-y + y)) + -z := by rw [← Rat.add_assoc x (-y) y]
    _ = (x + 0) + -z := by rw [Rat.neg_add_cancel]
    _ = x + -z := by rw [Rat.add_zero]
    _ = x - z := (Rat.sub_eq_add_neg x z).symm

/-- 和的差 = 差的和：(a + b) - (c + d) = (a - c) + (b - d)。【已证结论】 -/
theorem add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  calc (a + b) - (c + d) = (a + b) + -(c + d) := Rat.sub_eq_add_neg _ _
    _ = (a + b) + (-c + -d) := by rw [Rat.neg_add]
    _ = ((a + b) + -c) + -d := (Rat.add_assoc (a + b) (-c) (-d)).symm
    _ = (b + (a + -c)) + -d := by rw [add_rotate a b (-c)]
    _ = ((a + -c) + b) + -d := by rw [Rat.add_comm b (a + -c)]
    _ = (a + -c) + (b + -d) := Rat.add_assoc (a + -c) b (-d)
    _ = (a - c) + (b - d) := by rw [Rat.sub_eq_add_neg a c, Rat.sub_eq_add_neg b d]

/-- 1 ≠ 0。【已证结论】 -/
theorem one_ne_zero : (1 : Rat) ≠ 0 := Rat.ne_of_gt one_pos

/-- 1⁻¹ = 1。【已证结论】 -/
theorem inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel 1 one_ne_zero
  rw [Rat.one_mul] at h
  exact h

/-- eps 0 = 1。【已证结论】 -/
theorem eps_zero : eps 0 = 1 := by
  unfold eps
  rw [Rat.pow_zero, inv_one, Rat.mul_one]

/-- a⁻¹ ≠ 0 当 a ≠ 0。【已证结论】 -/
theorem inv_ne_zero {a : Rat} (h : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h0
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a h
  rw [h0, Rat.mul_zero] at h1
  exact one_ne_zero h1.symm

/-- 倒数再倒数：a⁻¹⁻¹ = a。【已证结论】 -/
theorem inv_inv' {a : Rat} (h : a ≠ 0) : a⁻¹⁻¹ = a := by
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a h
  have h2 : a⁻¹⁻¹ * a⁻¹ = 1 := Rat.inv_mul_cancel a⁻¹ (inv_ne_zero h)
  calc a⁻¹⁻¹ = a⁻¹⁻¹ * (a * a⁻¹) := by rw [h1, Rat.mul_one]
    _ = (a⁻¹⁻¹ * a) * a⁻¹ := (Rat.mul_assoc a⁻¹⁻¹ a a⁻¹).symm
    _ = (a * a⁻¹⁻¹) * a⁻¹ := by rw [Rat.mul_comm a⁻¹⁻¹ a]
    _ = a * (a⁻¹⁻¹ * a⁻¹) := Rat.mul_assoc a a⁻¹⁻¹ a⁻¹
    _ = a * 1 := by rw [h2]
    _ = a := Rat.mul_one _

/-- 0 < a < b → b⁻¹ < a⁻¹。【已证结论】 -/
theorem inv_lt_inv {a b : Rat} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have h1 := inv_antitone ha (Rat.le_of_lt hab)
  have hbpos : 0 < b := rat_lt_trans ha hab
  refine Rat.lt_of_le_of_ne h1 ?_
  intro h
  have hba : b = a := by
    rw [← inv_inv' (Rat.ne_of_gt hbpos), h, inv_inv' (Rat.ne_of_gt ha)]
  rw [hba] at hab
  exact Rat.lt_irrefl hab

/-- 0 ≤ -x → x ≤ 0。【已证结论】 -/
theorem le_of_neg_nonneg {x : Rat} (h : 0 ≤ -x) : x ≤ 0 := by
  have h' := Rat.neg_le_neg h
  rw [Rat.neg_neg, Rat.neg_zero] at h'
  exact h'

/-- 0 ≤ x → y ≤ 0 → x * y ≤ 0。【已证结论】 -/
theorem mul_nonneg_nonpos {x y : Rat} (hx : 0 ≤ x) (hy : y ≤ 0) : x * y ≤ 0 := by
  have hny : 0 ≤ -y := by
    have h := Rat.neg_le_neg hy
    rw [Rat.neg_zero] at h
    exact h
  have h : 0 ≤ x * -y := Rat.mul_nonneg hx hny
  have h2 := Rat.neg_le_neg h
  rw [Rat.neg_zero, Rat.mul_neg, Rat.neg_neg] at h2
  exact h2

/-- x ≤ 0 → 0 ≤ y → x * y ≤ 0。【已证结论】 -/
theorem mul_nonpos_nonneg {x y : Rat} (hx : x ≤ 0) (hy : 0 ≤ y) : x * y ≤ 0 := by
  have hnx : 0 ≤ -x := by
    have h := Rat.neg_le_neg hx
    rw [Rat.neg_zero] at h
    exact h
  have h : 0 ≤ -x * y := Rat.mul_nonneg hnx hy
  have h2 := Rat.neg_le_neg h
  rw [Rat.neg_zero, Rat.neg_mul, Rat.neg_neg] at h2
  exact h2

/-- 绝对值乘法：|x·y| = |x|·|y|。【已证结论】 -/
theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.nonneg_total x with hx | hx
  · rcases Rat.nonneg_total y with hy | hy
    · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
        Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
    · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos (le_of_neg_nonneg hy),
        Rat.abs_of_nonpos (mul_nonneg_nonpos hx (le_of_neg_nonneg hy)), Rat.mul_neg]
  · rcases Rat.nonneg_total y with hy | hy
    · rw [Rat.abs_of_nonpos (le_of_neg_nonneg hx), Rat.abs_of_nonneg hy,
        Rat.abs_of_nonpos (mul_nonpos_nonneg (le_of_neg_nonneg hx) hy), Rat.neg_mul]
    · have hprod : x * y = -x * -y := by
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      have hpos : 0 ≤ x * y := by rw [hprod]; exact Rat.mul_nonneg hx hy
      rw [Rat.abs_of_nonneg hpos, Rat.abs_of_nonpos (le_of_neg_nonneg hx),
        Rat.abs_of_nonpos (le_of_neg_nonneg hy), hprod]

/-- 乘法去分母：x > 0 时 x * (y / x) = y。【已证结论】 -/
theorem mul_div_cancel' (x : Rat) (hx : 0 < x) (y : Rat) : x * (y / x) = y := by
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm x y, Rat.mul_assoc,
    Rat.mul_inv_cancel x (Rat.ne_of_gt hx), Rat.mul_one]

/-! ## 5. DynReal 的环结构  -/

/-- 显式全局界：不依赖选择的柯西序列公共界。 -/
def seqBound (c : CauchySeq) : Rat :=
  (c.seq 0).abs + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0)
    + (c.seq (c.modulus 0)).abs + 1

theorem seqBound_pos (c : CauchySeq) : 0 < seqBound c := by
  have h1 : 0 ≤ (c.seq 0).abs
      + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0)
      + (c.seq (c.modulus 0)).abs :=
    Rat.add_nonneg (Rat.add_nonneg Rat.abs_nonneg
      (ratSum_nonneg (fun _ => Rat.abs_nonneg) _)) Rat.abs_nonneg
  have h4 := (Rat.add_lt_add_left
    (c := (c.seq 0).abs + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0)
      + (c.seq (c.modulus 0)).abs)).2 one_pos
  rw [Rat.add_zero] at h4
  have h5 : seqBound c = (c.seq 0).abs
      + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0)
      + (c.seq (c.modulus 0)).abs + 1 := rfl
  rw [h5]
  exact rat_lt_of_le_of_lt h1 h4

theorem seqBound_ge (c : CauchySeq) (n : Nat) : (c.seq n).abs ≤ seqBound c := by
  rcases Nat.lt_or_ge n (c.modulus 0) with hlt | hge
  · refine Rat.le_trans (cauchy_key c n) ?_
    calc (c.seq 0).abs + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) n
        ≤ (c.seq 0).abs
            + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0) :=
          (Rat.add_le_add_left (c := (c.seq 0).abs)).2
            (ratSum_mono (fun _ => Rat.abs_nonneg) (Nat.le_of_lt hlt))
      _ ≤ (c.seq 0).abs
            + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0)
            + (c.seq (c.modulus 0)).abs := le_add_of_nonneg_right _ _ Rat.abs_nonneg
      _ ≤ seqBound c := le_add_of_nonneg_right _ _ one_nonneg
  · have hspec := c.spec 0 n (c.modulus 0) hge (Nat.le_refl _)
    rw [eps_zero] at hspec
    have h1 : (c.seq n - c.seq (c.modulus 0)) + c.seq (c.modulus 0) = c.seq n :=
      Rat.sub_add_cancel
    have h2 : (c.seq n).abs ≤ (c.seq n - c.seq (c.modulus 0)).abs
        + (c.seq (c.modulus 0)).abs := by
      calc (c.seq n).abs = ((c.seq n - c.seq (c.modulus 0))
              + c.seq (c.modulus 0)).abs := by rw [h1]
        _ ≤ (c.seq n - c.seq (c.modulus 0)).abs
            + (c.seq (c.modulus 0)).abs := abs_add _ _
    have h3 : (c.seq n - c.seq (c.modulus 0)).abs + (c.seq (c.modulus 0)).abs
        < 1 + (c.seq (c.modulus 0)).abs :=
      (Rat.add_lt_add_right (c := (c.seq (c.modulus 0)).abs)).2 hspec
    have h4 : 1 + (c.seq (c.modulus 0)).abs ≤ seqBound c := by
      rw [Rat.add_comm 1 ((c.seq (c.modulus 0)).abs)]
      have hbase : 0 ≤ (c.seq 0).abs +
          ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0) :=
        Rat.add_nonneg Rat.abs_nonneg (ratSum_nonneg (fun _ => Rat.abs_nonneg) _)
      calc (c.seq (c.modulus 0)).abs + 1
          ≤ (c.seq 0).abs
              + ratSum (fun i => (c.seq (i + 1) - c.seq i).abs) (c.modulus 0)
              + ((c.seq (c.modulus 0)).abs + 1) :=
            le_add_of_nonneg_left _ _ hbase
        _ = seqBound c := by
            unfold seqBound
            rw [← Rat.add_assoc]
    exact Rat.le_trans (Rat.le_of_lt (rat_lt_of_le_of_lt h2 h3)) h4

/-- 深度水平：选 j 使 eps j < eps (k+1) / B（B > 0）。 -/
noncomputable def deepEpsLevel (B : Rat) (hB : 0 < B) (k : Nat) : Nat :=
  Classical.choose (eps_lt_of_pos (x := eps (k + 1) / B) (by
    rw [Rat.div_def]
    exact Rat.mul_pos (eps_pos (k + 1)) (Rat.inv_pos.2 hB)))

theorem deepEpsLevel_spec (B : Rat) (hB : 0 < B) (k : Nat) :
    eps (deepEpsLevel B hB k) < eps (k + 1) / B :=
  Classical.choose_spec (eps_lt_of_pos (x := eps (k + 1) / B) (by
    rw [Rat.div_def]
    exact Rat.mul_pos (eps_pos (k + 1)) (Rat.inv_pos.2 hB)))

/-- 逐点加法代表元。 -/
def seqAdd (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  modulus := fun k => Nat.max (a.modulus (k + 1)) (b.modulus (k + 1))
  spec := by
    intro k m n hm hn
    have ha := a.spec (k + 1) m n (Nat.le_trans (Nat.le_max_left _ _) hm)
        (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := b.spec (k + 1) m n (Nat.le_trans (Nat.le_max_right _ _) hm)
        (Nat.le_trans (Nat.le_max_right _ _) hn)
    calc ((a.seq m + b.seq m) - (a.seq n + b.seq n)).abs
        = ((a.seq m - a.seq n) + (b.seq m - b.seq n)).abs := by
          rw [add_sub_add]
      _ < eps (k + 1) + eps (k + 1) :=
          rat_lt_of_le_of_lt (abs_add _ _)
            (rat_lt_trans
              ((Rat.add_lt_add_right (c := (b.seq m - b.seq n).abs)).2 ha)
              ((Rat.add_lt_add_left (c := eps (k + 1))).2 hb))
      _ = eps k := eps_half k

/-- 逐点取负代表元。 -/
def seqNeg (a : CauchySeq) : CauchySeq where
  seq := fun n => -(a.seq n)
  modulus := a.modulus
  spec := by
    intro k m n hm hn
    have h := a.spec k m n hm hn
    have h1 : -(a.seq m) - -(a.seq n) = -(a.seq m - a.seq n) := by
      calc -(a.seq m) - -(a.seq n)
          = -(a.seq m) + -(-(a.seq n)) := Rat.sub_eq_add_neg _ _
        _ = -(a.seq m) + a.seq n := by rw [Rat.neg_neg]
        _ = a.seq n + -(a.seq m) := Rat.add_comm _ _
        _ = a.seq n - a.seq m := (Rat.sub_eq_add_neg _ _).symm
        _ = -(a.seq m - a.seq n) := (Rat.neg_sub _ _).symm
    rw [h1, Rat.abs_neg]
    exact h

/-- 逐点乘法代表元。模度取两分量在足够深精度水平的模度最大值；
    深度由对方序列的显式全局界经选择原理确定。 -/
noncomputable def seqMul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  modulus := fun k =>
    Nat.max (a.modulus (deepEpsLevel (seqBound b) (seqBound_pos b) k))
            (b.modulus (deepEpsLevel (seqBound a) (seqBound_pos a) k))
  spec := by
    intro k m n hm hn
    have hBapos := seqBound_pos a
    have hBbpos := seqBound_pos b
    have hma : m ≥ a.modulus (deepEpsLevel (seqBound b) hBbpos k) :=
      Nat.le_trans (Nat.le_max_left _ _) hm
    have hmb : m ≥ b.modulus (deepEpsLevel (seqBound a) hBapos k) :=
      Nat.le_trans (Nat.le_max_right _ _) hm
    have hna : n ≥ a.modulus (deepEpsLevel (seqBound b) hBbpos k) :=
      Nat.le_trans (Nat.le_max_left _ _) hn
    have hnb : n ≥ b.modulus (deepEpsLevel (seqBound a) hBapos k) :=
      Nat.le_trans (Nat.le_max_right _ _) hn
    have hda := a.spec (deepEpsLevel (seqBound b) hBbpos k) m n hma hna
    have hdb := b.spec (deepEpsLevel (seqBound a) hBapos k) m n hmb hnb
    have hda' : (a.seq m - a.seq n).abs < eps (k + 1) / seqBound b :=
      rat_lt_trans hda (deepEpsLevel_spec (seqBound b) hBbpos k)
    have hdb' : (b.seq m - b.seq n).abs < eps (k + 1) / seqBound a :=
      rat_lt_trans hdb (deepEpsLevel_spec (seqBound a) hBapos k)
    have hdecomp : a.seq m * (b.seq m - b.seq n) + b.seq n * (a.seq m - a.seq n)
        = a.seq m * b.seq m - a.seq n * b.seq n := by
      calc a.seq m * (b.seq m - b.seq n) + b.seq n * (a.seq m - a.seq n)
          = (a.seq m * b.seq m - a.seq m * b.seq n)
              + (b.seq n * a.seq m - b.seq n * a.seq n) := by rw [mul_sub, mul_sub]
        _ = (a.seq m * b.seq m - a.seq m * b.seq n)
              + (a.seq m * b.seq n - b.seq n * a.seq n) := by
              rw [Rat.mul_comm (b.seq n) (a.seq m)]
        _ = a.seq m * b.seq m - b.seq n * a.seq n := sub_add_sub_cancel _ _ _
        _ = a.seq m * b.seq m - a.seq n * b.seq n := by
              rw [Rat.mul_comm (b.seq n) (a.seq n)]
    calc (a.seq m * b.seq m - a.seq n * b.seq n).abs
        = (a.seq m * (b.seq m - b.seq n)
            + b.seq n * (a.seq m - a.seq n)).abs := by rw [← hdecomp]
      _ < eps (k + 1) + eps (k + 1) := by
          have hle : (a.seq m * (b.seq m - b.seq n)
              + b.seq n * (a.seq m - a.seq n)).abs
              ≤ (a.seq m * (b.seq m - b.seq n)).abs
                + (b.seq n * (a.seq m - a.seq n)).abs := abs_add _ _
          have hle2 : (a.seq m * (b.seq m - b.seq n)).abs
              + (b.seq n * (a.seq m - a.seq n)).abs
              ≤ (seqBound a) * (b.seq m - b.seq n).abs
                + (seqBound b) * (a.seq m - a.seq n).abs := by
            rw [abs_mul, abs_mul]
            exact add_le_add_both
              (Rat.mul_le_mul_of_nonneg_right (seqBound_ge a m) Rat.abs_nonneg)
              (Rat.mul_le_mul_of_nonneg_right (seqBound_ge b n) Rat.abs_nonneg)
          have ht1 : (seqBound a) * (b.seq m - b.seq n).abs < eps (k + 1) := by
            have h := Rat.mul_lt_mul_of_pos_left hdb' hBapos
            rw [mul_div_cancel' (seqBound a) hBapos (eps (k + 1))] at h
            exact h
          have ht2 : (seqBound b) * (a.seq m - a.seq n).abs < eps (k + 1) := by
            have h := Rat.mul_lt_mul_of_pos_left hda' hBbpos
            rw [mul_div_cancel' (seqBound b) hBbpos (eps (k + 1))] at h
            exact h
          exact rat_lt_of_le_of_lt (Rat.le_trans hle hle2) (rat_lt_trans
            ((Rat.add_lt_add_right
              (c := (seqBound b) * (a.seq m - a.seq n).abs)).2 ht1)
            ((Rat.add_lt_add_left (c := eps (k + 1))).2 ht2))
      _ = eps k := eps_half k

/-! ### 良定义性（相合性） -/

/-- 加法代表元的相合性。【已证结论】 -/
theorem seqAdd_congr {a₁ a₂ b₁ b₂ : CauchySeq}
    (h₁ : cauchyEquiv a₁ a₂) (h₂ : cauchyEquiv b₁ b₂) :
    cauchyEquiv (seqAdd a₁ b₁) (seqAdd a₂ b₂) := by
  intro k
  obtain ⟨N₁, hN₁⟩ := h₁ (k + 1)
  obtain ⟨N₂, hN₂⟩ := h₂ (k + 1)
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have ha := hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn)
  have hb := hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)
  calc ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)).abs
      = ((a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n)).abs := by
        rw [add_sub_add]
    _ < eps (k + 1) + eps (k + 1) :=
        rat_lt_of_le_of_lt (abs_add _ _)
          (rat_lt_trans
            ((Rat.add_lt_add_right (c := (b₁.seq n - b₂.seq n).abs)).2 ha)
            ((Rat.add_lt_add_left (c := eps (k + 1))).2 hb))
    _ = eps k := eps_half k

/-- 取负代表元的相合性。【已证结论】 -/
theorem seqNeg_congr {a₁ a₂ : CauchySeq} (h : cauchyEquiv a₁ a₂) :
    cauchyEquiv (seqNeg a₁) (seqNeg a₂) := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 : -(a₁.seq n) - -(a₂.seq n) = -(a₁.seq n - a₂.seq n) := by
    calc -(a₁.seq n) - -(a₂.seq n)
        = -(a₁.seq n) + -(-(a₂.seq n)) := Rat.sub_eq_add_neg _ _
      _ = -(a₁.seq n) + a₂.seq n := by rw [Rat.neg_neg]
      _ = a₂.seq n + -(a₁.seq n) := Rat.add_comm _ _
      _ = a₂.seq n - a₁.seq n := (Rat.sub_eq_add_neg _ _).symm
      _ = -(a₁.seq n - a₂.seq n) := (Rat.neg_sub _ _).symm
  show (-(a₁.seq n) - -(a₂.seq n)).abs < eps k
  rw [h1, Rat.abs_neg]
  exact hN n hn

/-- 乘法代表元的相合性：良定义性的核心洞，用全局界 + 阿基米德深度选择填上。
【已证结论】 -/
theorem seqMul_congr {a₁ a₂ b₁ b₂ : CauchySeq}
    (ha : cauchyEquiv a₁ a₂) (hb : cauchyEquiv b₁ b₂) :
    cauchyEquiv (seqMul a₁ b₁) (seqMul a₂ b₂) := by
  intro k
  have hBapos := seqBound_pos a₁
  have hBbpos := seqBound_pos b₂
  obtain ⟨N₁, hN₁⟩ := hb (deepEpsLevel (seqBound a₁) hBapos k)
  obtain ⟨N₂, hN₂⟩ := ha (deepEpsLevel (seqBound b₂) hBbpos k)
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have hn₁ := hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn)
  have hn₂ := hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)
  have hn₁' : (b₁.seq n - b₂.seq n).abs < eps (k + 1) / seqBound a₁ :=
    rat_lt_trans hn₁ (deepEpsLevel_spec (seqBound a₁) hBapos k)
  have hn₂' : (a₁.seq n - a₂.seq n).abs < eps (k + 1) / seqBound b₂ :=
    rat_lt_trans hn₂ (deepEpsLevel_spec (seqBound b₂) hBbpos k)
  have hdecomp : a₁.seq n * (b₁.seq n - b₂.seq n) + b₂.seq n * (a₁.seq n - a₂.seq n)
      = a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n := by
    calc a₁.seq n * (b₁.seq n - b₂.seq n) + b₂.seq n * (a₁.seq n - a₂.seq n)
        = (a₁.seq n * b₁.seq n - a₁.seq n * b₂.seq n)
            + (b₂.seq n * a₁.seq n - b₂.seq n * a₂.seq n) := by rw [mul_sub, mul_sub]
      _ = (a₁.seq n * b₁.seq n - a₁.seq n * b₂.seq n)
            + (a₁.seq n * b₂.seq n - b₂.seq n * a₂.seq n) := by
            rw [Rat.mul_comm (b₂.seq n) (a₁.seq n)]
      _ = a₁.seq n * b₁.seq n - b₂.seq n * a₂.seq n := sub_add_sub_cancel _ _ _
      _ = a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n := by
            rw [Rat.mul_comm (b₂.seq n) (a₂.seq n)]
  calc (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n).abs
      = (a₁.seq n * (b₁.seq n - b₂.seq n)
            + b₂.seq n * (a₁.seq n - a₂.seq n)).abs := by rw [← hdecomp]
    _ < eps (k + 1) + eps (k + 1) := by
        have hle : (a₁.seq n * (b₁.seq n - b₂.seq n)
            + b₂.seq n * (a₁.seq n - a₂.seq n)).abs
            ≤ (a₁.seq n * (b₁.seq n - b₂.seq n)).abs
              + (b₂.seq n * (a₁.seq n - a₂.seq n)).abs := abs_add _ _
        have hle2 : (a₁.seq n * (b₁.seq n - b₂.seq n)).abs
            + (b₂.seq n * (a₁.seq n - a₂.seq n)).abs
            ≤ (seqBound a₁) * (b₁.seq n - b₂.seq n).abs
              + (seqBound b₂) * (a₁.seq n - a₂.seq n).abs := by
          rw [abs_mul, abs_mul]
          exact add_le_add_both
            (Rat.mul_le_mul_of_nonneg_right (seqBound_ge a₁ n) Rat.abs_nonneg)
            (Rat.mul_le_mul_of_nonneg_right (seqBound_ge b₂ n) Rat.abs_nonneg)
        have ht1 : (seqBound a₁) * (b₁.seq n - b₂.seq n).abs < eps (k + 1) := by
          have h := Rat.mul_lt_mul_of_pos_left hn₁' hBapos
          rw [mul_div_cancel' (seqBound a₁) hBapos (eps (k + 1))] at h
          exact h
        have ht2 : (seqBound b₂) * (a₁.seq n - a₂.seq n).abs < eps (k + 1) := by
          have h := Rat.mul_lt_mul_of_pos_left hn₂' hBbpos
          rw [mul_div_cancel' (seqBound b₂) hBbpos (eps (k + 1))] at h
          exact h
        exact rat_lt_of_le_of_lt (Rat.le_trans hle hle2) (rat_lt_trans
          ((Rat.add_lt_add_right
            (c := (seqBound b₂) * (a₁.seq n - a₂.seq n).abs)).2 ht1)
          ((Rat.add_lt_add_left (c := eps (k + 1))).2 ht2))
    _ = eps k := eps_half k

/-! ### DynReal 上的运算与环定律 -/

/-- DynReal 加法。 -/
def dAdd (x y : DynReal) : DynReal :=
  Quotient.lift₂ (fun a b => Quotient.mk instSetoidCauchySeq (seqAdd a b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (seqAdd_congr h₁ h₂)) x y

/-- DynReal 取负。 -/
def dNeg (x : DynReal) : DynReal :=
  Quotient.lift (fun a => Quotient.mk instSetoidCauchySeq (seqNeg a))
    (fun _ _ h => Quotient.sound (seqNeg_congr h)) x

/-- DynReal 乘法。 -/
noncomputable def dMul (x y : DynReal) : DynReal :=
  Quotient.lift₂ (fun a b => Quotient.mk instSetoidCauchySeq (seqMul a b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (seqMul_congr h₁ h₂)) x y

/-- 逐点相等的代表元给出同一个 DynReal。【已证结论】 -/
theorem cauchyEquiv_of_pointwise {a b : CauchySeq} (h : ∀ n, a.seq n = b.seq n) :
    cauchyEquiv a b := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  rw [h n, Rat.sub_self, Rat.abs_zero]
  exact eps_pos k

theorem dAdd_comm (x y : DynReal) : dAdd x y = dAdd y x := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n + b.seq n = b.seq n + a.seq n
  exact Rat.add_comm _ _

theorem dAdd_assoc (x y z : DynReal) : dAdd (dAdd x y) z = dAdd x (dAdd y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n + b.seq n + c.seq n = a.seq n + (b.seq n + c.seq n)
  exact Rat.add_assoc _ _ _

theorem dAdd_zero (x : DynReal) : dAdd x (ofQ 0) = x := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n + (constSeq 0).seq n = a.seq n
  exact Rat.add_zero _

theorem dNeg_add_cancel (x : DynReal) : dAdd (dNeg x) x = ofQ 0 := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show -(a.seq n) + a.seq n = (constSeq 0).seq n
  exact Rat.neg_add_cancel _

theorem dMul_comm (x y : DynReal) : dMul x y = dMul y x := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n * b.seq n = b.seq n * a.seq n
  exact Rat.mul_comm _ _

theorem dMul_assoc (x y z : DynReal) : dMul (dMul x y) z = dMul x (dMul y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n * b.seq n * c.seq n = a.seq n * (b.seq n * c.seq n)
  exact Rat.mul_assoc _ _ _

theorem dMul_zero (x : DynReal) : dMul x (ofQ 0) = ofQ 0 := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n * (constSeq 0).seq n = (constSeq 0).seq n
  exact Rat.mul_zero _

theorem dMul_one (x : DynReal) : dMul x (ofQ 1) = x := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n * (constSeq 1).seq n = a.seq n
  exact Rat.mul_one _

theorem dMul_distrib (x y z : DynReal) :
    dMul x (dAdd y z) = dAdd (dMul x y) (dMul x z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  apply cauchyEquiv_of_pointwise
  intro n
  show a.seq n * (b.seq n + c.seq n) = a.seq n * b.seq n + a.seq n * c.seq n
  exact Rat.mul_add _ _ _

/-! ### 十进制精度阈值与 ConvergentProcess 结构 -/

/-- 十进制精度阈值 10^(-n)。 -/
def powTen (n : Nat) : Rat := ((10 ^ n : Nat) : Rat)⁻¹

theorem natCast_pow (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Nat.pow_succ, Rat.pow_succ, natCast_mul, ih]

theorem ten_lt_two_pow (n : Nat) : 10 ^ n < 2 ^ (10 * n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : 10 ^ (m + 1) = 10 * 10 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have e : 10 * (m + 1) + 1 = (10 * m + 1) + 10 := by omega
    have h10 : (2 : Nat) ^ 10 = 1024 := by decide
    have h2 : 2 ^ (10 * (m + 1) + 1) = 2 ^ (10 * m + 1) * 1024 := by
      rw [e, Nat.pow_add, h10]
    rw [h1, h2]
    omega

theorem powTen_pos (n : Nat) : 0 < powTen n :=
  Rat.inv_pos.2 ((Rat.natCast_pos).2
    (Nat.lt_of_lt_of_le (by decide) (Nat.one_le_pow n 10 (by decide))))

/-- eps (10n+1) < 10^(-n)：十进制位数认证的深度条款。【已证结论】 -/
theorem eps_lt_powTen (n : Nat) : eps (10 * n + 1) < powTen n := by
  unfold eps powTen
  rw [Rat.one_mul]
  refine inv_lt_inv ((Rat.natCast_pos).2 (Nat.one_le_pow n 10 (by decide))) ?_
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← natCast_pow 2 (10 * n + 1)]
  exact (Rat.natCast_lt_natCast).2 (ten_lt_two_pow n)

/-- 收敛过程：草案五要素的完整结构——序列、模度、收敛证明、极限、信息增益。
    infoSpec：infoGain n 认证第 n 位十进制（模度水平 infoGain n 处
    分辨率严格细于 10^(-n)）。 -/
structure ConvergentProcess where
  seq : Nat → Rat
  modulus : Nat → Nat
  spec : ∀ k m n, m ≥ modulus k → n ≥ modulus k → (seq m - seq n).abs < eps k
  lim : DynReal
  conv : lim = Quotient.mk instSetoidCauchySeq ⟨seq, modulus, spec⟩
  infoGain : Nat → Nat
  infoSpec : ∀ n, eps (infoGain n) < powTen n

/-- 实嵌入（正向）：每个 DynReal 都是某个收敛过程的极限。【已证结论】 -/
theorem dynReal_is_process_limit (x : DynReal) :
    ∃ p : ConvergentProcess, p.lim = x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  refine ⟨⟨a.seq, a.modulus, a.spec, Quotient.mk instSetoidCauchySeq a, rfl,
    fun n => 10 * n + 1, fun n => eps_lt_powTen n⟩, rfl⟩

/-- real_embedding 的可构造核心：ℚ 嵌入单射 + 每个 DynReal 都由收敛过程实现。
    剩余洞：ℝ 本身的构造（core 无 Mathlib 实数）与序理论、完备性——如实挂账。
【已证结论】 -/
theorem real_embedding_core :
    (∀ x : DynReal, ∃ p : ConvergentProcess, p.lim = x) ∧
    (∀ q r : Rat, ofQ q = ofQ r → q = r) :=
  ⟨dynReal_is_process_limit, fun _ _ h => ofQ_injective h⟩

/-! ## Part 3：π 的收敛过程实例 -/

/-! ### 幂次与序辅助引理 -/

/-- Rat 幂次加法。【已证结论】 -/
theorem ratPow_add (x : Rat) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ k ih =>
    calc x ^ (m + (k + 1)) = x ^ ((m + k) + 1) := by rw [Nat.add_assoc]
      _ = x ^ (m + k) * x := Rat.pow_succ _ _
      _ = x ^ m * x ^ k * x := by rw [ih]
      _ = x ^ m * (x ^ k * x) := Rat.mul_assoc _ _ _
      _ = x ^ m * x ^ (k + 1) := by rw [Rat.pow_succ]

/-- 0 ≤ x ≤ 1 时幂不超过 1。【已证结论】 -/
theorem pow_le_one (x : Rat) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) : x ^ n ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hx1 (Rat.pow_nonneg hx))
      (by rw [Rat.mul_one]; exact ih)

/-- 0 ≤ x ≤ 1 时幂单调递减：m ≤ n 则 x^n ≤ x^m。【已证结论】 -/
theorem pow_le_pow_self (x : Rat) (hx : 0 ≤ x) (hx1 : x ≤ 1) (m n : Nat) (hmn : m ≤ n) :
    x ^ n ≤ x ^ m := by
  calc x ^ n = x ^ (m + (n - m)) := by
        rw [show m + (n - m) = n from by omega]
    _ = x ^ m * x ^ (n - m) := ratPow_add x m (n - m)
    _ ≤ x ^ m * 1 :=
        Rat.mul_le_mul_of_nonneg_left (pow_le_one x hx hx1 (n - m)) (Rat.pow_nonneg hx)
    _ ≤ x ^ m := by rw [Rat.mul_one]; exact Rat.le_refl

/-- 同底幂单调：0 ≤ x ≤ y 则 x^n ≤ y^n。【已证结论】 -/
theorem pow_le_pow_of_le (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left hxy
        (Rat.pow_nonneg (Rat.le_trans hx hxy)))

/-- 正数倒数单调（≤ 版）。【已证结论】 -/
theorem inv_le_inv_of_le {a b : Rat} (hab : a ≤ b) (ha : 0 < a) : b⁻¹ ≤ a⁻¹ := by
  by_cases h : a = b
  · rw [h]
    exact Rat.le_refl
  · exact Rat.le_of_lt (inv_lt_inv ha ((Rat.lt_iff_le_and_ne).2 ⟨hab, h⟩))

/-- Nat 序嵌入 Rat 保持 ≤。【已证结论】 -/
theorem natCast_le_natCast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  rcases Nat.lt_or_ge a b with h1 | h1
  · exact Rat.le_of_lt ((Rat.natCast_lt_natCast).2 h1)
  · rw [show a = b from Nat.le_antisymm h h1]
    exact Rat.le_refl

/-- y ≤ 0 时 x + y ≤ x。【已证结论】 -/
theorem add_le_of_nonpos_right (x y : Rat) (hy : y ≤ 0) : x + y ≤ x := by
  have h := (Rat.add_le_add_right (c := x)).2 hy
  rw [Rat.add_comm, Rat.zero_add] at h
  exact h

/-- q ≤ p 则 0 ≤ p - q。【已证结论】 -/
theorem sub_nonneg_of_le {p q : Rat} (h : q ≤ p) : 0 ≤ p - q := by
  rcases Rat.nonneg_total (p - q) with h1 | h1
  · exact h1
  · -- h1 : 0 ≤ -(p - q)
    have h2 : p - q ≤ 0 := by
      have hx := Rat.neg_le_neg h1
      rw [Rat.neg_neg, Rat.neg_zero] at hx
      exact hx
    have hp : p ≤ q := by
      have h3 := (Rat.add_le_add_left (c := q)).2 h2
      rw [Rat.add_comm, Rat.sub_add_cancel, Rat.add_zero] at h3
      exact h3
    have hpq : p = q := Rat.le_antisymm hp h
    rw [show p - q = 0 from by rw [hpq]; exact Rat.sub_self]
    exact Rat.le_refl

/-- 乘积消去：x * y⁻¹ * (z * y) = x * z。【已证结论】 -/
theorem mul_inv_mul_cancel (x y z : Rat) (hy : y ≠ 0) :
    x * y⁻¹ * (z * y) = x * z := by
  rw [Rat.mul_assoc, Rat.mul_comm (y : Rat)⁻¹ (z * y), Rat.mul_assoc z y (y : Rat)⁻¹,
    Rat.mul_inv_cancel _ hy, Rat.mul_one]

/-- 倒数乘积消去：y⁻¹ * (y * z) = z。【已证结论】 -/
theorem inv_mul_cancel_left'' (y z : Rat) (hy : y ≠ 0) : y⁻¹ * (y * z) = z := by
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hy, Rat.one_mul]

/-- 倒数乘积消去：y⁻¹ * (z * y) = z。【已证结论】 -/
theorem inv_mul_cancel_left' (y z : Rat) (hy : y ≠ 0) : y⁻¹ * (z * y) = z := by
  rw [Rat.mul_comm z y, inv_mul_cancel_left'' y z hy]

/-- 正自然数分数比较：a/b ≤ (num/den)·(c/d) 由交叉相乘判定。【已证结论】 -/
theorem natFrac_le {a b c d num den : Nat} (hb : 0 < b) (hd : 0 < d) (hden : 0 < den)
    (h : a * (den * d) ≤ num * c * b) :
    ((a : Rat) / (b : Rat)) ≤
      (((num : Rat) / (den : Rat)) * ((c : Rat) / (d : Rat))) := by
  have hbr : 0 < (b : Rat) := Rat.natCast_pos.2 hb
  have hdr : 0 < (d : Rat) := Rat.natCast_pos.2 hd
  have hdenr : 0 < (den : Rat) := Rat.natCast_pos.2 hden
  have hbz : (b : Rat) ≠ 0 := Rat.ne_of_gt hbr
  have hdz : (d : Rat) ≠ 0 := Rat.ne_of_gt hdr
  have hdenz : (den : Rat) ≠ 0 := Rat.ne_of_gt hdenr
  have hr2 : (den : Rat) * (d : Rat) * (b : Rat) = (den : Rat) * (b : Rat) * (d : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_comm (d : Rat) (b : Rat), ← Rat.mul_assoc]
  have hr3 : (c : Rat) * ((den : Rat) * (b : Rat)) = (den : Rat) * ((c : Rat) * (b : Rat)) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (c : Rat) (den : Rat), Rat.mul_assoc]
  have hc1 : (b : Rat)⁻¹ * ((den : Rat) * (d : Rat) * (b : Rat))
      = (den : Rat) * (d : Rat) :=
    inv_mul_cancel_left' (b : Rat) ((den : Rat) * (d : Rat)) hbz
  have hc3 : ((num : Rat) * (den : Rat)⁻¹) * ((c : Rat) * (d : Rat)⁻¹)
      * ((den : Rat) * (d : Rat) * (b : Rat)) = (num : Rat) * (c : Rat) * (b : Rat) := by
    rw [Rat.mul_assoc, hr2,
      mul_inv_mul_cancel (c : Rat) (d : Rat) ((den : Rat) * (b : Rat)) hdz,
      hr3, Rat.mul_assoc, inv_mul_cancel_left'' (den : Rat) ((c : Rat) * (b : Rat)) hdenz,
      Rat.mul_assoc]
  simp only [Rat.div_def]
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.mul_pos (Rat.mul_pos hdenr hdr) hbr)
  rw [Rat.mul_assoc, hc1, hc3, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
  exact natCast_le_natCast h

/-! ### 级数部分和与 arctan 项 -/

/-- 部分和：S n = Σ_{i<n} f i。 -/
def seriesSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => seriesSum f n + f n

theorem seriesSum_succ (f : Nat → Rat) (n : Nat) :
    seriesSum f (n + 1) = seriesSum f n + f n := rfl

theorem seriesSum_add_two (f : Nat → Rat) (n : Nat) :
    seriesSum f (n + 2) = seriesSum f n + f n + f (n + 1) := by
  show seriesSum f ((n + 1) + 1) = seriesSum f n + f n + f (n + 1)
  rw [seriesSum_succ, seriesSum_succ]

/-- 自然数奇偶分解。【已证结论】 -/
theorem parity (n : Nat) : ∃ t, n = 2 * t ∨ n = 2 * t + 1 := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, h⟩
    rcases h with h | h
    · exact ⟨t, Or.inr (by rw [h])⟩
    · exact ⟨t + 1, Or.inl (by rw [h]; omega)⟩

/-- x ≤ y + z 则 x - z ≤ y。【已证结论】 -/
theorem sub_le_of_le_add {x y z : Rat} (h : x ≤ y + z) : x - z ≤ y :=
  (Rat.add_le_add_right (c := z)).1 (by rw [Rat.sub_add_cancel]; exact h)

/-- 减法右侧：a ≤ b 则 a - c ≤ b - c。【已证结论】 -/
theorem sub_le_sub_right {a b : Rat} (h : a ≤ b) (c : Rat) : a - c ≤ b - c := by
  have h2 := (Rat.add_le_add_right (c := -c)).2 h
  rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h2
  exact h2

/-- 减法左侧：a ≤ b 则 c - b ≤ c - a。【已证结论】 -/
theorem sub_le_sub_left {a b : Rat} (h : a ≤ b) (c : Rat) : c - b ≤ c - a := by
  refine sub_le_of_le_add ?_
  have h1 : (c - a) + b = c + (b - a) := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-a) b, ← Rat.sub_eq_add_neg]
  rw [h1]
  exact le_add_of_nonneg_right _ _ (sub_nonneg_of_le h)

/-- (-1) 的偶次幂。【已证结论】 -/
theorem negOne_pow_even (k : Nat) : (-1 : Rat) ^ (2 * k) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by omega, Rat.pow_succ, Rat.pow_succ, ih,
      Rat.one_mul, Rat.mul_neg, Rat.mul_one, Rat.neg_neg]

/-- (-1) 的奇次幂。【已证结论】 -/
theorem negOne_pow_odd (k : Nat) : (-1 : Rat) ^ (2 * k + 1) = -1 := by
  rw [Rat.pow_succ, negOne_pow_even, Rat.one_mul]

/-- (-1) 乘任何数。【已证结论】 -/
theorem mul_neg_one (A : Rat) : (-1 : Rat) * A = -A := by
  rw [Rat.neg_mul, Rat.one_mul]

/-- 1 的任意次幂。【已证结论】 -/
theorem rat_one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => rw [Rat.pow_zero]
  | succ m ih => rw [Rat.pow_succ, ih, Rat.one_mul]

/-- k < 2^k。【已证结论】 -/
theorem nat_lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h4 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have h5 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega

/-- k < 4·2^k + 1。【已证结论】 -/
theorem nat_lt_four_two_pow (k : Nat) : k < 4 * 2 ^ k + 1 := by
  have h := nat_lt_two_pow k
  omega

/-- arctan 级数第 i 项：(-1)^i · x^(2i+1) / (2i+1)。 -/
def atanTerm (x : Rat) (i : Nat) : Rat :=
  (-1 : Rat) ^ i * x ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat)

theorem atanTerm_even (x : Rat) (k : Nat) :
    atanTerm x (2 * k) = x ^ (4 * k + 1) / ((4 * k + 1 : Nat) : Rat) := by
  unfold atanTerm
  rw [negOne_pow_even, Rat.one_mul, show (2 * (2 * k) + 1 : Nat) = 4 * k + 1 from by omega]

theorem atanTerm_odd (x : Rat) (k : Nat) :
    atanTerm x (2 * k + 1) = -(x ^ (4 * k + 3) / ((4 * k + 3 : Nat) : Rat)) := by
  unfold atanTerm
  rw [negOne_pow_odd, show (2 * (2 * k + 1) + 1 : Nat) = 4 * k + 3 from by omega,
    mul_neg_one, Rat.div_def, Rat.neg_mul, ← Rat.div_def]

/-- 分母为正自然数时商的非负性。【已证结论】 -/
theorem ratDiv_nonneg {a : Rat} {b : Nat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / ((b : Nat) : Rat) := by
  simp only [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 hb)))

/-- 偶项非负。【已证结论】 -/
theorem atanTerm_even_nonneg (x : Rat) (k : Nat) (hx : 0 ≤ x) :
    0 ≤ atanTerm x (2 * k) := by
  rw [atanTerm_even]
  exact ratDiv_nonneg (Rat.pow_nonneg hx) (by omega)

/-- 奇项非正。【已证结论】 -/
theorem atanTerm_odd_nonpos (x : Rat) (k : Nat) (hx : 0 ≤ x) :
    atanTerm x (2 * k + 1) ≤ 0 := by
  rw [atanTerm_odd]
  have h : 0 ≤ x ^ (4 * k + 3) / ((4 * k + 3 : Nat) : Rat) :=
    ratDiv_nonneg (Rat.pow_nonneg hx) (by omega)
  have h2 := Rat.neg_le_neg h
  rw [Rat.neg_zero] at h2
  exact h2

/-- q ≤ p 则 q - p ≤ 0。【已证结论】 -/
theorem sub_nonpos_of_le {p q : Rat} (h : q ≤ p) : q - p ≤ 0 := by
  have h1 := sub_nonneg_of_le h
  have h2 := Rat.neg_le_neg h1
  rw [Rat.neg_zero] at h2
  have h3 : q - p = -(p - q) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm, Rat.neg_neg]
  rw [h3]
  exact h2

/-- 通用：0 ≤ x ≤ 1、t ≥ 1 时 x^(t+2)/(t+2) ≤ x^t/t。【已证结论】 -/
theorem ratDiv_le_div (x : Rat) (hx : 0 ≤ x) (hx1 : x ≤ 1) (t : Nat) (ht : 1 ≤ t) :
    x ^ (t + 2) / ((t + 2 : Nat) : Rat) ≤ x ^ t / ((t : Nat) : Rat) := by
  have h1 : x ^ (t + 2) ≤ x ^ t := pow_le_pow_self x hx hx1 t (t + 2) (by omega)
  have hd1 : 0 < ((t + 2 : Nat) : Rat) := Rat.natCast_pos.2 (by omega)
  have hdt : 0 < ((t : Nat) : Rat) := Rat.natCast_pos.2 ht
  have hc : 0 ≤ ((t + 2 : Nat) : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hd1)
  have h2 : x ^ (t + 2) * ((t + 2 : Nat) : Rat)⁻¹ ≤ x ^ t * ((t + 2 : Nat) : Rat)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right h1 hc
  have h3 : x ^ t * ((t + 2 : Nat) : Rat)⁻¹ ≤ x ^ t * ((t : Nat) : Rat)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_left (inv_le_inv_of_le (natCast_le_natCast (by omega)) hdt)
      (Rat.pow_nonneg hx)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.le_trans h2 h3

/-- 偶奇配对非负：a_{2k} + a_{2k+1} ≥ 0。【已证结论】 -/
theorem atanPair_pos (x : Rat) (k : Nat) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ atanTerm x (2 * k) + atanTerm x (2 * k + 1) := by
  rw [atanTerm_even, atanTerm_odd, ← Rat.sub_eq_add_neg]
  exact sub_nonneg_of_le (ratDiv_le_div x hx hx1 (4 * k + 1) (by omega))

/-- 奇偶配对非正：a_{2k+1} + a_{2k+2} ≤ 0。【已证结论】 -/
theorem atanPair_neg (x : Rat) (k : Nat) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    atanTerm x (2 * k + 1) + atanTerm x (2 * k + 2) ≤ 0 := by
  rw [atanTerm_odd, show (2 * k + 2 : Nat) = 2 * (k + 1) from by omega, atanTerm_even,
    show (4 * (k + 1) + 1 : Nat) = 4 * k + 5 from by omega, Rat.add_comm, ← Rat.sub_eq_add_neg]
  exact sub_nonpos_of_le (ratDiv_le_div x hx hx1 (4 * k + 3) (by omega))

/-- 偶部分和递增。【已证结论】 -/
theorem atanMonoEven (x : Rat) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k l : Nat) (hkl : k ≤ l) :
    seriesSum (atanTerm x) (2 * k) ≤ seriesSum (atanTerm x) (2 * l) := by
  revert hkl
  induction l with
  | zero =>
    intro hkl
    have hk0 : k = 0 := by omega
    rw [hk0]
    exact Rat.le_refl
  | succ l ih =>
    intro hkl
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · have hstep : seriesSum (atanTerm x) (2 * l)
        ≤ seriesSum (atanTerm x) (2 * (l + 1)) := by
        rw [show (2 * (l + 1) : Nat) = 2 * l + 2 from by omega, seriesSum_add_two,
          Rat.add_assoc]
        exact le_add_of_nonneg_right _ _ (atanPair_pos x l hx hx1)
      exact Rat.le_trans (ih (Nat.le_of_lt_succ hk)) hstep
    · rw [show k = l + 1 from Nat.le_antisymm hkl hk]
      exact Rat.le_refl

/-- 奇部分和递减。【已证结论】 -/
theorem atanMonoOdd (x : Rat) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k l : Nat) (hkl : k ≤ l) :
    seriesSum (atanTerm x) (2 * l + 1) ≤ seriesSum (atanTerm x) (2 * k + 1) := by
  revert hkl
  induction l with
  | zero =>
    intro hkl
    have hk0 : k = 0 := by omega
    rw [hk0]
    exact Rat.le_refl
  | succ l ih =>
    intro hkl
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · have hstep : seriesSum (atanTerm x) (2 * (l + 1) + 1)
        ≤ seriesSum (atanTerm x) (2 * l + 1) := by
        rw [show (2 * (l + 1) + 1 : Nat) = 2 * l + 1 + 2 from by omega, seriesSum_add_two,
          Rat.add_assoc]
        exact add_le_of_nonpos_right _ _ (atanPair_neg x l hx hx1)
      exact Rat.le_trans hstep (ih (Nat.le_of_lt_succ hk))
    · rw [show k = l + 1 from Nat.le_antisymm hkl hk]
      exact Rat.le_refl

/-- 交叉：偶部分和 ≤ 奇部分和。【已证结论】 -/
theorem atanCross (x : Rat) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k j : Nat) :
    seriesSum (atanTerm x) (2 * k) ≤ seriesSum (atanTerm x) (2 * j + 1) := by
  rcases Nat.lt_or_ge j k with hj | hj
  · -- j < k：S_{2k} ≤ S_{2(k-1)+1} ≤ S_{2j+1}
    have hjs : (2 * k : Nat) = 2 * (k - 1) + 2 := by omega
    have h1 : seriesSum (atanTerm x) (2 * k)
        ≤ seriesSum (atanTerm x) (2 * (k - 1) + 1) := by
      rw [hjs, seriesSum_add_two]
      have hao := atanTerm_odd_nonpos x (k - 1) hx
      calc seriesSum (atanTerm x) (2 * (k - 1)) + atanTerm x (2 * (k - 1))
              + atanTerm x (2 * (k - 1) + 1)
            ≤ seriesSum (atanTerm x) (2 * (k - 1)) + atanTerm x (2 * (k - 1)) :=
            add_le_of_nonpos_right _ _ hao
        _ = seriesSum (atanTerm x) (2 * (k - 1) + 1) := by
            rw [seriesSum_succ]
    have h2 := atanMonoOdd x hx hx1 j (k - 1) (by omega)
    exact Rat.le_trans h1 h2
  · -- j ≥ k：S_{2k} ≤ S_{2j} ≤ S_{2j+1}
    have h1 := atanMonoEven x hx hx1 k j hj
    rw [seriesSum_succ]
    exact Rat.le_trans h1 (le_add_of_nonneg_right _ _ (atanTerm_even_nonneg x j hx))

/-- 三明治：m,n ≥ 2t 时 |S_m - S_n| ≤ S_{2t+1} - S_{2t} = a_{2t}。【已证结论】 -/
theorem atanSandwich (x : Rat) (hx : 0 < x) (hx1 : x ≤ 1) (t m n : Nat) (hm : 2 * t ≤ m)
    (hn : 2 * t ≤ n) :
    (seriesSum (atanTerm x) m - seriesSum (atanTerm x) n).abs
      ≤ seriesSum (atanTerm x) (2 * t + 1) - seriesSum (atanTerm x) (2 * t) := by
  have hloM : seriesSum (atanTerm x) (2 * t) ≤ seriesSum (atanTerm x) m := by
    rcases parity m with ⟨s, hs⟩
    rcases hs with hs | hs
    · rw [hs]
      exact atanMonoEven x (Rat.le_of_lt hx) hx1 t s (by omega)
    · rw [hs]
      exact atanCross x (Rat.le_of_lt hx) hx1 t s
  have hhiM : seriesSum (atanTerm x) m ≤ seriesSum (atanTerm x) (2 * t + 1) := by
    rcases parity m with ⟨s, hs⟩
    rcases hs with hs | hs
    · rw [hs]
      exact atanCross x (Rat.le_of_lt hx) hx1 s t
    · rw [hs]
      exact atanMonoOdd x (Rat.le_of_lt hx) hx1 t s (by omega)
  have hloN : seriesSum (atanTerm x) (2 * t) ≤ seriesSum (atanTerm x) n := by
    rcases parity n with ⟨s, hs⟩
    rcases hs with hs | hs
    · rw [hs]
      exact atanMonoEven x (Rat.le_of_lt hx) hx1 t s (by omega)
    · rw [hs]
      exact atanCross x (Rat.le_of_lt hx) hx1 t s
  have hhiN : seriesSum (atanTerm x) n ≤ seriesSum (atanTerm x) (2 * t + 1) := by
    rcases parity n with ⟨s, hs⟩
    rcases hs with hs | hs
    · rw [hs]
      exact atanCross x (Rat.le_of_lt hx) hx1 s t
    · rw [hs]
      exact atanMonoOdd x (Rat.le_of_lt hx) hx1 t s (by omega)
  rcases Rat.le_total (a := seriesSum (atanTerm x) m) (b := seriesSum (atanTerm x) n) with h | h
  · -- S m ≤ S n：|S m - S n| = S n - S m
    rw [abs_sub_comm, Rat.abs_of_nonneg (sub_nonneg_of_le h)]
    exact Rat.le_trans (sub_le_sub_right hhiN (seriesSum (atanTerm x) m))
      (sub_le_sub_left hloM (seriesSum (atanTerm x) (2 * t + 1)))
  · -- S n ≤ S m：|S m - S n| = S m - S n
    rw [Rat.abs_of_nonneg (sub_nonneg_of_le h)]
    exact Rat.le_trans (sub_le_sub_right hhiM (seriesSum (atanTerm x) n))
      (sub_le_sub_left hloN (seriesSum (atanTerm x) (2 * t + 1)))

/-- (1/2)^n = (2^n)⁻¹。【已证结论】 -/
theorem pow_half (n : Nat) : (1 / 2 : Rat) ^ n = ((2 ^ n : Nat) : Rat)⁻¹ := by
  induction n with
  | zero => rw [Rat.pow_zero, natCast_pow_two, Rat.pow_zero, inv_one]
  | succ m ih =>
    rw [Rat.pow_succ, ih, show (1 / 2 : Rat) = ((2 : Nat) : Rat)⁻¹ from by
      rw [Rat.div_def, Rat.one_mul]
      rfl, ← Rat.inv_mul_rev, ← natCast_mul, Nat.mul_comm, ← Nat.pow_succ]

/-- eps k = (2^k)⁻¹。【已证结论】 -/
theorem eps_eq_inv (k : Nat) : eps k = ((2 ^ k : Nat) : Rat)⁻¹ := by
  unfold eps
  rw [Rat.one_mul, ← natCast_pow_two]

/-- 部分和配对差：S_{2n+1} - S_{2n} = f(2n)。【已证结论】 -/
theorem seriesSum_pair_diff (f : Nat → Rat) (n : Nat) :
    seriesSum f (2 * n + 1) - seriesSum f (2 * n) = f (2 * n) := by
  rw [seriesSum_succ, Rat.add_comm, Rat.add_sub_cancel]

/-- 阿基米德 arctan 级数（x = 1）是 Cauchy 列。 -/
def atanCauchyOne : CauchySeq :=
  ⟨seriesSum (atanTerm 1), fun k => 2 ^ (k + 1), fun k m n hm hn => by
    have ht : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h := atanSandwich 1 (by decide) (by decide) (2 ^ k) m n (by rw [ht]; exact hm)
      (by rw [ht]; exact hn)
    rw [seriesSum_pair_diff, atanTerm_even, rat_one_pow] at h
    rw [eps_eq_inv]
    refine rat_lt_of_le_of_lt h ?_
    rw [Rat.div_def, Rat.one_mul]
    exact inv_lt_inv ((Rat.natCast_pos).2 (Nat.one_le_pow k 2 (by decide)))
      ((Rat.natCast_lt_natCast).2 (by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega))⟩

/-! ### x ∈ (0, 1/2] 的 arctan 级数与 Machin 实例 -/

/-- 1/2 ≤ 1。【已证结论】 -/
theorem one_half_le_one : (1:Rat) / 2 ≤ 1 := by
  rw [Rat.div_def, Rat.one_mul, ← inv_one]
  exact inv_le_inv_of_le (by decide : (1:Rat) ≤ 2) (by decide : (0:Rat) < 1)

/-- 0 < 1/5。【已证结论】 -/
theorem one_fifth_pos : (0:Rat) < 1 / 5 := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.2 (by decide : (0:Rat) < 5)

/-- 1/5 ≤ 1/2。【已证结论】 -/
theorem one_fifth_le_half : (1:Rat) / 5 ≤ 1 / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  exact inv_le_inv_of_le (by decide : (2:Rat) ≤ 5) (by decide : (0:Rat) < 2)

/-- 0 < 1/239。【已证结论】 -/
theorem one_239_pos : (0:Rat) < 1 / 239 := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.2 (by decide : (0:Rat) < 239)

/-- 1/239 ≤ 1/2。【已证结论】 -/
theorem one_239_le_half : (1:Rat) / 239 ≤ 1 / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  exact inv_le_inv_of_le (by decide : (2:Rat) ≤ 239) (by decide : (0:Rat) < 2)

/-- x ∈ (0, 1/2] 的 arctan 级数是 Cauchy 列，模度 k = 2k+2。 -/
def atanCauchyHalf (x : Rat) (hx : 0 < x) (hx12 : x ≤ 1 / 2) : CauchySeq :=
  ⟨seriesSum (atanTerm x), fun k => 2 * k + 2, fun k m n hm hn => by
    have hx0 : 0 ≤ x := Rat.le_of_lt hx
    have hx1 : x ≤ 1 := Rat.le_trans hx12 one_half_le_one
    have h := atanSandwich x hx hx1 (k + 1) m n (by omega) (by omega)
    rw [seriesSum_pair_diff, atanTerm_even,
      show (4 * (k + 1) + 1 : Nat) = 4 * k + 5 from by omega] at h
    have hstep1 : x ^ (4 * k + 5) / ((4 * k + 5 : Nat) : Rat) ≤ x ^ (4 * k + 5) := by
      have h1 : ((4 * k + 5 : Nat) : Rat)⁻¹ ≤ 1 := by
        have h1a := inv_le_inv_of_le (natCast_le_natCast (by omega : (1:Nat) ≤ 4 * k + 5))
          (by decide : (0:Rat) < 1)
        rwa [show ((1:Nat):Rat) = 1 from rfl, inv_one] at h1a
      have h2a : x ^ (4 * k + 5) / ((4 * k + 5 : Nat) : Rat) ≤ x ^ (4 * k + 5) := by
        rw [Rat.div_def]
        refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg hx0)) ?_
        rw [Rat.mul_one]
        exact Rat.le_refl
      exact h2a
    have hstep2 : x ^ (4 * k + 5) ≤ (1 / 2 : Rat) ^ (4 * k + 5) :=
      pow_le_pow_of_le x (1 / 2) hx0 hx12 (4 * k + 5)
    rw [eps_eq_inv]
    refine rat_lt_of_le_of_lt (Rat.le_trans (Rat.le_trans h hstep1) hstep2) ?_
    rw [pow_half (4 * k + 5)]
    exact inv_lt_inv ((Rat.natCast_pos).2 (Nat.one_le_pow k 2 (by decide)))
      ((Rat.natCast_lt_natCast).2 (Nat.pow_lt_pow_of_lt (by decide) (by omega)))⟩

/-- Machin 级数（x = 1/5）是 Cauchy 列。 -/
def atanCauchyFifth : CauchySeq := atanCauchyHalf (1 / 5) one_fifth_pos one_fifth_le_half

/-- Machin 级数（x = 1/239）是 Cauchy 列。 -/
def atanCauchy239 : CauchySeq := atanCauchyHalf (1 / 239) one_239_pos one_239_le_half

/-! ### 信息增益认证 -/

/-- 10^n < 2^(4n+1)。【已证结论】 -/
theorem ten_lt_two_pow_four (n : Nat) : 10 ^ n < 2 ^ (4 * n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
    have h2 : 1 ≤ 2 ^ (4 * m + 1) := Nat.one_le_pow (4 * m + 1) 2 (by decide)
    have h3 : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : 2 ^ (4 * (m + 1) + 1) = 16 * 2 ^ (4 * m + 1) := by
      rw [show (4 * (m + 1) + 1 : Nat) = (4 * m + 1) + 4 from by omega, Nat.pow_add,
        show (2 ^ 4 : Nat) = 16 from by decide, Nat.mul_comm]
    omega

/-- 阿基米德信息增益：模度水平 4n+1 即可认证 n 位十进制。 -/
theorem infoGainArch_spec (n : Nat) : eps (4 * n + 1) < powTen n := by
  unfold eps powTen
  rw [Rat.one_mul, ← natCast_pow_two]
  refine inv_lt_inv (Rat.natCast_pos.2 (Nat.one_le_pow n 10 (by decide))) ?_
  exact (Rat.natCast_lt_natCast).2 (ten_lt_two_pow_four n)

/-- 模度水平 2^(4n+2) 处，阿基米德级数尾项误差 < 10^-n。 -/
theorem atanOne_error_cert (n : Nat) :
    (seriesSum (atanTerm 1) (2 ^ (4 * n + 2))
        - seriesSum (atanTerm 1) (2 ^ (4 * n + 1))).abs < powTen n := by
  have h2n : 2 * 2 ^ (4 * n) = 2 ^ (4 * n + 1) := by
    rw [show (4 * n + 1 : Nat) = (4 * n) + 1 from by omega, Nat.pow_add, Nat.pow_one,
      Nat.mul_comm 2 (2 ^ (4 * n))]
  have h4n : 2 ^ (4 * n + 2) = 4 * 2 ^ (4 * n) := by
    rw [show (4 * n + 2 : Nat) = (4 * n) + 2 from by omega, Nat.pow_add,
      show (2 ^ 2 : Nat) = 4 from by decide, Nat.mul_comm (2 ^ (4 * n)) 4]
  have h := atanSandwich 1 (by decide) (by decide) (2 ^ (4 * n)) (2 ^ (4 * n + 2))
    (2 ^ (4 * n + 1)) (by rw [h4n]; omega) (by rw [h2n]; omega)
  rw [seriesSum_pair_diff, atanTerm_even, rat_one_pow] at h
  refine rat_lt_of_le_of_lt h ?_
  rw [Rat.div_def, Rat.one_mul]
  unfold powTen
  refine inv_lt_inv (Rat.natCast_pos.2 (Nat.one_le_pow n 10 (by decide))) ?_
  exact (Rat.natCast_lt_natCast).2 (by
    have h1 := ten_lt_two_pow_four n
    have h2 : 2 ^ (4 * n + 1) < 2 ^ (4 * n + 2) :=
      Nat.pow_lt_pow_of_lt (by decide) (by omega)
    omega)

/-! ### 收敛过程实例 -/

/-- 阿基米德收敛过程：π 的 arctan(1) 级数表示。 -/
def piArchProcess : ConvergentProcess where
  seq := atanCauchyOne.seq
  modulus := atanCauchyOne.modulus
  spec := atanCauchyOne.spec
  lim := Quotient.mk instSetoidCauchySeq atanCauchyOne
  conv := rfl
  infoGain := fun n => 4 * n + 1
  infoSpec := infoGainArch_spec

/-- 5·eps(k+4) < eps k。【已证结论】 -/
theorem eps_five_lt (k : Nat) : (5 : Rat) * eps (k + 4) < eps k := by
  rw [eps_eq_inv, eps_eq_inv]
  have hp : (2 ^ (k + 4) : Nat) = 2 ^ k * 16 := by
    rw [Nat.pow_add, show (2 ^ 4 : Nat) = 16 from by decide]
  rw [hp, natCast_mul, Rat.inv_mul_rev]
  have hY : 0 < ((2 ^ k : Nat) : Rat) := Rat.natCast_pos.2 (Nat.one_le_pow k 2 (by decide))
  have hcore : (5:Rat) * ((16:Nat):Rat)⁻¹ < 1 := by
    have h := Rat.mul_lt_mul_of_pos_right (by decide : (5:Rat) < 16)
      (Rat.inv_pos.2 (by decide : (0:Rat) < 16))
    rwa [Rat.mul_inv_cancel 16 (Rat.ne_of_gt (by decide : (0:Rat) < 16))] at h
  calc (5:Rat) * (((16:Nat):Rat)⁻¹ * ((2^k:Nat):Rat)⁻¹)
      = (5:Rat) * ((16:Nat):Rat)⁻¹ * ((2^k:Nat):Rat)⁻¹ := by rw [Rat.mul_assoc]
    _ < 1 * ((2^k:Nat):Rat)⁻¹ :=
      Rat.mul_lt_mul_of_pos_right hcore (Rat.inv_pos.2 hY)
    _ = ((2^k:Nat):Rat)⁻¹ := Rat.one_mul _

/-- a·b − a·c = a·(b−c)。【已证结论】 -/
theorem rat_mul_sub (a b c : Rat) : a * b - a * c = a * (b - c) := by
  rw [Rat.sub_eq_add_neg, ← Rat.mul_neg, ← Rat.mul_add, ← Rat.sub_eq_add_neg]

/-- (a−c)−(b−d) = (a−b)−(c−d)。【已证结论】 -/
theorem sub_sub_distr (a b c d : Rat) : (a - c) - (b - d) = (a - b) - (c - d) := by
  have h1 : (a - c) - (b - d) = a + (-c + (-b + d)) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
      Rat.neg_add, Rat.neg_neg]
  have h2 : (a - b) - (c - d) = a + (-b + (-c + d)) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
      Rat.neg_add, Rat.neg_neg]
  rw [h1, h2, Rat.add_left_comm (-c) (-b) d]

/-- Machin 组合 4·arctan(1/5) − arctan(1/239) 的部分和。 -/
def machinSeq (n : Nat) : Rat :=
  4 * seriesSum (atanTerm (1 / 5)) n - seriesSum (atanTerm (1 / 239)) n

/-- Machin 组合是 Cauchy 列，模度 k = 2(k+4)+2。 -/
def machinCauchy : CauchySeq where
  seq := machinSeq
  modulus := fun k => 2 * (k + 4) + 2
  spec := by
    intro k m n hm hn
    have hmod : (atanCauchyHalf (1 / 5) one_fifth_pos one_fifth_le_half).modulus (k + 4)
        = 2 * (k + 4) + 2 := rfl
    have hmod2 : (atanCauchyHalf (1 / 239) one_239_pos one_239_le_half).modulus (k + 4)
        = 2 * (k + 4) + 2 := rfl
    have ha := (atanCauchyHalf (1 / 5) one_fifth_pos one_fifth_le_half).spec (k + 4) m n
      (by rw [hmod]; omega) (by rw [hmod]; omega)
    have hb := (atanCauchyHalf (1 / 239) one_239_pos one_239_le_half).spec (k + 4) m n
      (by rw [hmod2]; omega) (by rw [hmod2]; omega)
    have hsplit : machinSeq m - machinSeq n
        = 4 * (seriesSum (atanTerm (1 / 5)) m - seriesSum (atanTerm (1 / 5)) n)
          - (seriesSum (atanTerm (1 / 239)) m - seriesSum (atanTerm (1 / 239)) n) := by
      unfold machinSeq
      rw [sub_sub_distr, rat_mul_sub]
    rw [hsplit]
    have htri : (4 * (seriesSum (atanTerm (1 / 5)) m - seriesSum (atanTerm (1 / 5)) n)
          - (seriesSum (atanTerm (1 / 239)) m - seriesSum (atanTerm (1 / 239)) n)).abs
        ≤ (4 * (seriesSum (atanTerm (1 / 5)) m
            - seriesSum (atanTerm (1 / 5)) n)).abs
          + (seriesSum (atanTerm (1 / 239)) m
            - seriesSum (atanTerm (1 / 239)) n).abs := by
      have e : 4 * (seriesSum (atanTerm (1 / 5)) m - seriesSum (atanTerm (1 / 5)) n)
          - (seriesSum (atanTerm (1 / 239)) m - seriesSum (atanTerm (1 / 239)) n)
          = 4 * (seriesSum (atanTerm (1 / 5)) m - seriesSum (atanTerm (1 / 5)) n)
            + -(seriesSum (atanTerm (1 / 239)) m
              - seriesSum (atanTerm (1 / 239)) n) := by
        rw [Rat.sub_eq_add_neg]
      rw [e]
      have h1 := abs_add (4 * (seriesSum (atanTerm (1 / 5)) m
          - seriesSum (atanTerm (1 / 5)) n))
        (-(seriesSum (atanTerm (1 / 239)) m
          - seriesSum (atanTerm (1 / 239)) n))
      rw [Rat.abs_neg] at h1
      exact h1
    have h4 : (4 * (seriesSum (atanTerm (1 / 5)) m
          - seriesSum (atanTerm (1 / 5)) n)).abs
        = (4:Rat) * (seriesSum (atanTerm (1 / 5)) m
          - seriesSum (atanTerm (1 / 5)) n).abs := by
      rw [abs_mul, Rat.abs_of_nonneg (by decide : (0:Rat) ≤ 4)]
    refine rat_lt_of_le_of_lt (Rat.le_trans htri
      (by rw [h4]; exact Rat.le_refl)) ?_
    have h1 := Rat.mul_lt_mul_of_pos_left ha (by decide : (0:Rat) < 4)
    have hle : (4:Rat) * (seriesSum (atanTerm (1 / 5)) m
          - seriesSum (atanTerm (1 / 5)) n).abs
          + (seriesSum (atanTerm (1 / 239)) m
            - seriesSum (atanTerm (1 / 239)) n).abs
        ≤ (4:Rat) * eps (k + 4) + eps (k + 4) :=
      Rat.le_trans ((Rat.add_le_add_right (c := (seriesSum (atanTerm (1 / 239)) m
          - seriesSum (atanTerm (1 / 239)) n).abs)).2 (Rat.le_of_lt h1))
        ((Rat.add_le_add_left (a := (seriesSum (atanTerm (1 / 239)) m
          - seriesSum (atanTerm (1 / 239)) n).abs)).2 (Rat.le_of_lt hb))
    refine rat_lt_of_le_of_lt hle ?_
    have hsum : (5:Rat) * eps (k + 4) = (4:Rat) * eps (k + 4) + eps (k + 4) := by
      have h5 : (4:Rat) + 1 = 5 := by
        rw [show ((4:Rat)) = ((4:Nat):Rat) from rfl, show ((1:Rat)) = ((1:Nat):Rat) from rfl,
          ← Rat.natCast_add]
        rfl
      rw [← h5, Rat.add_mul, Rat.one_mul]
    have hbc := eps_five_lt k
    rw [hsum] at hbc
    exact hbc

/-- Machin 收敛过程：4·arctan(1/5) − arctan(1/239)。
    其极限与 π_A 重合需 arctan 加法公式，如实挂账。【洞挂账】 -/
def piMachinProcess : ConvergentProcess where
  seq := machinCauchy.seq
  modulus := machinCauchy.modulus
  spec := machinCauchy.spec
  lim := Quotient.mk instSetoidCauchySeq machinCauchy
  conv := rfl
  infoGain := fun n => 4 * n + 1
  infoSpec := infoGainArch_spec

end T0pi
