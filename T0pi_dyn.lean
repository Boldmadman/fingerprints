/- τ0π 动态数学：收敛过程代数补全（缺口①②③）
   core Lean 4.36，无 Mathlib。判死条款跑前锁定。
   T1 生成定理（缺口②） T2 代数（缺口①） T3 丢结构（缺口①之敌） T4 塌缩（缺口③） -/

namespace T0pi

/-! ## 二进尺度 dyad k = 2^{-k} -/

def dyad : Nat → Rat
  | 0 => 1
  | k + 1 => dyad k / 2

theorem dyad_pos : ∀ k, dyad k > 0
  | 0 => by decide
  | k + 1 => by
      have h := dyad_pos k
      simp only [dyad]
      grind

theorem dyad_antitone (k : Nat) : dyad (k + 1) < dyad k := by
  have h := dyad_pos k
  simp only [dyad]
  grind

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc))
    (fun h => by
      rw [← h] at hbc
      exact absurd (Rat.le_antisymm (Rat.le_of_lt hab) (Rat.le_of_lt hbc))
        (Rat.ne_of_lt hab))

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : a ≤ c := Rat.le_trans hab (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro h
    rw [← h] at hbc
    exact absurd (rat_lt_trans hbc
      (Rat.lt_of_le_of_ne hab (Ne.symm (Rat.ne_of_lt hbc)))) (Rat.lt_irrefl (a := b))
  exact Rat.lt_of_le_of_ne h1 hne

theorem dyad_le_of_le : ∀ n k, k ≤ n → dyad n ≤ dyad k
  | 0, k, h => by
      cases k with
      | zero => exact Rat.le_refl
      | succ k' => exact absurd h (Nat.not_succ_le_zero k')
  | n + 1, k, h => by
      cases Nat.eq_or_lt_of_le h with
      | inl heq => exact heq ▸ Rat.le_refl
      | inr hlt =>
        have h1 := dyad_le_of_le n k (Nat.le_of_lt_succ hlt)
        exact Rat.le_trans (Rat.le_of_lt (dyad_antitone n)) h1

theorem dyad_lt_of_lt : ∀ n k, k < n → dyad n < dyad k
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | n + 1, k, h => by
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl heq => exact heq ▸ dyad_antitone k
      | inr hlt => exact rat_lt_trans (dyad_antitone n) (dyad_lt_of_lt n k hlt)

/-- 纯内核基例：1 = 1 / 2^0（替代 decide +native，合规 v2 一.1/一.3）。 -/
theorem one_div_pow_zero : (1 : Rat) / ((2^0 : Nat) : Rat) = 1 := by
  have hcast : ((2^0 : Nat) : Rat) = 1 := rfl
  rw [hcast]
  have hdiv : (1 : Rat) / 1 = 1 * (1 : Rat)⁻¹ := rfl
  rw [hdiv, Rat.inv_eq_of_mul_eq_one (a := 1) (b := 1) (Rat.one_mul 1), Rat.one_mul]

theorem dyad_eq_inv_pow : ∀ k, dyad k = 1 / ((2 ^ k : Nat) : Rat)
  | 0 => (one_div_pow_zero).symm
  | k + 1 => by
      have h := dyad_eq_inv_pow k
      have hp : dyad k > 0 := dyad_pos k
      simp only [dyad, h, Nat.pow_succ]
      grind

/-! ## 绝对值 -/

def qabs (x : Rat) : Rat := if x ≤ 0 then -x else x

theorem qabs_nonneg (x : Rat) : 0 ≤ qabs x := by
  unfold qabs; split <;> grind

theorem qabs_eq_self {x : Rat} (h : 0 < x) : qabs x = x := by
  unfold qabs; split
  · grind
  · rfl

theorem qabs_triangle (a b : Rat) : qabs (a + b) ≤ qabs a + qabs b := by
  unfold qabs
  split <;> split <;> split <;> grind

/-! ## 倒数反序 -/

/-- 0 < b < a ⟹ 1/a < 1/b -/
theorem inv_lt_inv {a b : Rat} (hb : 0 < b) (hba : b < a) : 1 / a < 1 / b := by
  have ha : 0 < a := rat_lt_trans hb hba
  have hna : a ≠ 0 := Ne.symm (Rat.ne_of_lt ha)
  have hnb : b ≠ 0 := Ne.symm (Rat.ne_of_lt hb)
  have hia : 0 < 1 / a := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.2 ha
  have hcancel : a * (1 / a) = 1 := by
    rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_one]
    exact Rat.mul_inv_cancel a hna
  have hcancel2 : b * (1 / b) = 1 := by
    rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_one]
    exact Rat.mul_inv_cancel b hnb
  have h1 : b * (1 / a) < a * (1 / a) := Rat.mul_lt_mul_of_pos_right hba hia
  rw [hcancel] at h1
  have h2 : b * (1 / a) < b * (1 / b) := by rw [hcancel2]; exact h1
  exact (Rat.mul_lt_mul_left hb).mp h2

/-! ## 收敛过程 -/

/-- 收敛过程：序列 + 极限 + 模函数（生成规则的可计算表示）。
    mod_spec：n ≥ mod k 时 |seq n - lim| < 2^{-k}。 -/
structure Proc where
  seq : Nat → Rat
  lim : Rat
  mod : Nat → Nat
  mod_spec : ∀ k n, mod k ≤ n → qabs (seq n - lim) < dyad k
  mod_mono : ∀ k, mod k ≤ mod (k + 1)

/-! ## T1 生成定理（缺口②）：连续性是模度生成器 -/

/-- 生成定理：c-双尺度连续 f 把模度 μ 生成为新模度 k ↦ μ(k+c)。
    连续性不是保结构，是生成结构——这是"生成"维度的形式化。 -/
theorem proc_map_spec (p : Proc) (f : Rat → Rat) (c : Nat)
    (hcont : ∀ k x y, qabs (x - y) < dyad (k + c) → qabs (f x - f y) < dyad k)
    (k n : Nat) (hn : p.mod (k + c) ≤ n) :
    qabs (f (p.seq n) - f p.lim) < dyad k :=
  hcont k (p.seq n) p.lim (p.mod_spec (k + c) n hn)

/-! ## T2 代数（缺口①）：过程加法与结合律 -/

/-- 过程加法：模度取 max(μx(k+1), μy(k+1)) -/
def procAdd (p q : Proc) : Proc where
  seq := fun n => p.seq n + q.seq n
  lim := p.lim + q.lim
  mod := fun k => max (p.mod (k + 1)) (q.mod (k + 1))
  mod_spec := by
    intro k n hn
    have h1 : p.mod (k + 1) ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have h2 : q.mod (k + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hp := p.mod_spec (k + 1) n h1
    have hq := q.mod_spec (k + 1) n h2
    have htri : qabs (p.seq n + q.seq n - (p.lim + q.lim))
        ≤ qabs (p.seq n - p.lim) + qabs (q.seq n - q.lim) := by
      have h1' : p.seq n + q.seq n - (p.lim + q.lim)
          = (p.seq n - p.lim) + (q.seq n - q.lim) := by grind
      rw [h1']
      exact qabs_triangle _ _
    have hscale : dyad (k + 1) + dyad (k + 1) = dyad k := by
      have hk := dyad_pos k
      simp only [dyad]
      grind
    have hsum : qabs (p.seq n - p.lim) + qabs (q.seq n - q.lim)
        < dyad (k + 1) + dyad (k + 1) := by grind
    rw [hscale] at hsum
    exact rat_lt_of_le_of_lt htri hsum
  mod_mono := by
    intro k
    exact Nat.max_le.2 ⟨Nat.le_trans (p.mod_mono (k + 1)) (Nat.le_max_left _ _),
      Nat.le_trans (q.mod_mono (k + 1)) (Nat.le_max_right _ _)⟩

/-- 过程级结合律（同伦意义，F5 的严格化）：两种结合极限相同，
    且模度互界——括号移动使模度平移一格，严格相等不成立。
    这不是缺陷：恰是"过程结构不可被极限化压缩"的代数体现。 -/
theorem procAdd_assoc_homotopic (p q r : Proc) :
    (procAdd (procAdd p q) r).lim = (procAdd p (procAdd q r)).lim ∧
    ∀ k, (procAdd (procAdd p q) r).mod k ≤ (procAdd p (procAdd q r)).mod (k + 1) ∧
         (procAdd p (procAdd q r)).mod k ≤ (procAdd (procAdd p q) r).mod (k + 1) := by
  refine ⟨Rat.add_assoc _ _ _, fun k => ⟨?_, ?_⟩⟩
  · -- LHS.mod k = max (max (p.mod (k+2)) (q.mod (k+2))) (r.mod (k+1))
    have hL : (procAdd (procAdd p q) r).mod k
        = max (max (p.mod (k + 2)) (q.mod (k + 2))) (r.mod (k + 1)) := rfl
    have hR : (procAdd p (procAdd q r)).mod (k + 1)
        = max (p.mod (k + 2)) (max (q.mod (k + 3)) (r.mod (k + 3))) := rfl
    rw [hL, hR, Nat.max_le]
    refine ⟨?_, ?_⟩
    · exact Nat.max_le.2 ⟨Nat.le_max_left _ _,
        Nat.le_trans (q.mod_mono (k + 2))
          (Nat.le_trans (Nat.le_max_left (q.mod (k + 3)) (r.mod (k + 3)))
            (Nat.le_max_right (p.mod (k + 2))
              (max (q.mod (k + 3)) (r.mod (k + 3)))))⟩
    · exact Nat.le_trans (r.mod_mono (k + 1))
        (Nat.le_trans (r.mod_mono (k + 2))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  · have hL : (procAdd p (procAdd q r)).mod k
        = max (p.mod (k + 1)) (max (q.mod (k + 2)) (r.mod (k + 2))) := rfl
    have hR : (procAdd (procAdd p q) r).mod (k + 1)
        = max (max (p.mod (k + 3)) (q.mod (k + 3))) (r.mod (k + 2)) := rfl
    rw [hL, hR, Nat.max_le]
    refine ⟨?_, ?_⟩
    · exact Nat.le_trans (p.mod_mono (k + 1))
        (Nat.le_trans (p.mod_mono (k + 2))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    · exact Nat.max_le.2
        ⟨Nat.le_trans (q.mod_mono (k + 2))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
        Nat.le_max_right _ _⟩

/-! ## T3 丢结构定理（缺口①之敌）：同极限、速率指数分离 -/

/-- 过程一：seq n = 2^{-n}，模度 k+1 -/
def procDyad : Proc where
  seq := fun n => dyad n
  lim := 0
  mod := fun k => k + 1
  mod_spec := by
    intro k n hn
    have hpos : dyad n > 0 := dyad_pos n
    have hq : qabs (dyad n - 0) = dyad n := by
      have h0 : dyad n - 0 = dyad n := by grind
      rw [h0, qabs_eq_self hpos]
    rw [hq]
    exact dyad_lt_of_lt n k (Nat.lt_of_succ_le hn)
  mod_mono := by
    intro k
    exact Nat.succ_le_succ (Nat.le_succ k)

/-- 过程二：seq n = 1/(n+1)，模度 2^k —— 同极限 0，慢得多 -/
def procInv : Proc where
  seq := fun n => 1 / ((n + 1 : Nat) : Rat)
  lim := 0
  mod := fun k => 2 ^ k
  mod_spec := by
    intro k n hn
    have hpos : 0 < 1 / ((n + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.inv_pos.2 (Rat.natCast_pos.2 (Nat.succ_pos n))
    have hq : qabs (1 / ((n + 1 : Nat) : Rat) - 0) = 1 / ((n + 1 : Nat) : Rat) := by
      have h0 : 1 / ((n + 1 : Nat) : Rat) - 0 = 1 / ((n + 1 : Nat) : Rat) := by grind
      rw [h0, qabs_eq_self hpos]
    rw [hq, dyad_eq_inv_pow]
    have h2 : ((2 ^ k : Nat) : Rat) < ((n + 1 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.2 (Nat.lt_succ_of_le hn)
    have h3 : 0 < ((2 ^ k : Nat) : Rat) := Rat.natCast_pos.2 (Nat.two_pow_pos k)
    exact inv_lt_inv h3 h2
  mod_mono := by
    intro k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hpow]
    exact Nat.le_mul_of_pos_right _ (by decide)

/-- 速率分离引理：∀ c, ∃ k, 2^k > c·(k+1) -/
theorem rate_separation : ∀ c : Nat, ∃ k, 2 ^ k > c * (k + 1) := by
  intro c
  refine ⟨c + 2, ?_⟩
  have key : ∀ d : Nat, 4 ≤ d → 2 ^ d ≥ d * d := by
    intro d
    induction d with
    | zero => intro h; exact absurd h (by decide)
    | succ d' ih =>
      intro h
      cases Nat.lt_or_ge d' 4 with
      | inl hlt =>
        have hd4 : d' + 1 = 4 := by omega
        rw [hd4]
        decide
      | inr hge =>
        have hprev : 2 ^ d' ≥ d' * d' := ih hge
        have hpow : 2 ^ (d' + 1) = 2 ^ d' * 2 := Nat.pow_succ 2 d'
        have h1 : d' * d' ≥ 2 * d' + 1 := by
          have hd3 : d' ≥ 3 := by omega
          have ha : d' * d' ≥ 3 * d' := Nat.mul_le_mul hd3 (Nat.le_refl d')
          have hb : 3 * d' ≥ 2 * d' + 1 := by omega
          exact Nat.le_trans hb ha
        have h2 : (d' + 1) * (d' + 1) = d' * d' + 2 * d' + 1 := by
          rw [Nat.mul_succ, Nat.succ_mul]
          omega
        have h3 : 2 * (d' * d') ≥ (d' + 1) * (d' + 1) := by omega
        omega
  cases Nat.lt_or_ge c 4 with
  | inl hlt =>
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc with h0 | h1 | h2' | h3'
    · subst h0; decide
    · subst h1; decide
    · subst h2'; decide
    · subst h3'; decide
  | inr hge =>
    have hpow : 2 ^ (c + 2) = 2 ^ c * 2 * 2 := by rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : 2 ^ c ≥ c * c := key c hge
    have h2 : 2 ^ c * 2 * 2 ≥ c * c * 4 := by
      have h4 : 2 ^ c * 2 * 2 = 2 ^ c * 4 := by omega
      rw [h4]
      exact Nat.mul_le_mul h1 (Nat.le_refl 4)
    have h3 : c * c * 4 > c * (c + 3) := by
      have hc1 : c ≥ 1 := by omega
      have h5 : c * c * 4 = c * (4 * c) := by
        rw [Nat.mul_assoc, Nat.mul_comm c 4]
      have h6 : 4 * c ≥ c + 4 := by omega
      have h7 : c * (4 * c) ≥ c * (c + 4) := Nat.mul_le_mul (Nat.le_refl c) h6
      have h8 : c * (c + 4) = c * (c + 3) + c := by
        rw [Nat.mul_add, Nat.mul_add]
        have t : c * 4 = c * 3 + c := by
          rw [show (4 : Nat) = 3 + 1 from rfl, Nat.mul_add, Nat.mul_one]
        rw [t]
        omega
      have h10 : c * (c + 3) + c > c * (c + 3) := by omega
      omega
    have hnorm : c * (c + 2 + 1) = c * (c + 3) := rfl
    rw [hnorm]
    omega

/-- 丢结构定理：两过程极限相同（都是 0），但模度指数分离——
    ∀ c, ∃ k, 2^k > c·(k+1)。极限化操作把这一切压缩成一个数。 -/
theorem limit_loses_structure :
    procDyad.lim = procInv.lim ∧
    ∀ c : Nat, ∃ k, procInv.mod k > c * procDyad.mod k := by
  refine ⟨rfl, ?_⟩
  intro c
  obtain ⟨k, hk⟩ := rate_separation c
  exact ⟨k, hk⟩

/-! ## T4 塌缩定理（缺口③）：Type III 在对象层为空 -/

/-- 经典收敛（∀ε>0 ∃N ∀n≥N, |x_n - lim| < ε）⟹ 存在模函数。
    对 Rat 序列，比较可判定，Classical.choice 直接抽出模度——
    故"有收敛无速率"（Type III）在经典逻辑对象层不存在，
    I/II/III 分类是证明层现象，不是对象层三分。 -/
theorem classical_collapse (seq : Nat → Rat) (lim : Rat)
    (hconv : ∀ ε : Rat, ε > 0 → ∃ N, ∀ n, N ≤ n → qabs (seq n - lim) < ε) :
    ∃ mod : Nat → Nat, ∀ k n, mod k ≤ n → qabs (seq n - lim) < dyad k := by
  have hP : ∀ k, ∃ N, ∀ n, N ≤ n → qabs (seq n - lim) < dyad k := by
    intro k
    exact hconv (dyad k) (dyad_pos k)
  refine ⟨fun k => Classical.choose (hP k), fun k n hn => ?_⟩
  exact Classical.choose_spec (hP k) n hn

end T0pi
