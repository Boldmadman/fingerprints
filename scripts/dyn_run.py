# -*- coding: utf-8 -*-
"""dyn_run.py — 动态数学三缺口暴力推演（预注册 dyn_prereg.md）
Decimal 80 位精度；π 三序列经验模度 μ(k)=min{n: |x_n−π|<2^{-k}}，k=1..24。
验证 A 速率分离 / B Lipschitz 生成 / C 加法 max 公式 / D 丢结构量化。
判死条款 D-DYN-1/2/3 对照（D-DYN-3 按预注册原式与 Lean T1 修正式双口径报告）。
"""
from decimal import Decimal, getcontext
import json, time

getcontext().prec = 80
KMAX = 24
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")
THRESH = [Decimal(2) ** (-k) for k in range(1, KMAX + 1)]  # THRESH[i] = 2^{-(i+1)}

def mu_of(seq, target=None, cap_n=None, kmax=KMAX):
    """经验模度：mus[i] = min{n: |x_n − target| < 2^{-(i+1)}}。要求误差单调不增。"""
    if target is None:
        target = PI
    thresh = [Decimal(2) ** (-k) for k in range(1, kmax + 1)]
    mus = [None] * kmax
    ptr = 0
    n = 0
    for x in seq:
        err = abs(x - target)
        while ptr < kmax and err < thresh[ptr]:
            mus[ptr] = n
            ptr += 1
        if ptr >= kmax:
            return mus, n
        n += 1
        if cap_n is not None and n > cap_n:
            return mus, n
    return mus, n

def leibniz():
    """4·Σ(−1)^n/(2n+1)，部分和 S_n（误差单调递减）。"""
    s = Decimal(0)
    n = 0
    while True:
        yield 4 * s
        s += (Decimal(1) if n % 2 == 0 else Decimal(-1)) / (2 * n + 1)
        n += 1

def machin():
    """π = 16·arctan(1/5) − 4·arctan(1/239)，部分和（误差单调递减）。
    n>45 后项在 80 位精度下为 0，直接 yield（避免大幂溢出）。"""
    s = Decimal(0)
    n = 0
    while True:
        yield s
        if n <= 45:
            sign = Decimal(1) if n % 2 == 0 else Decimal(-1)
            t1 = Decimal(16) * sign / (Decimal(5) ** (2 * n + 1) * (2 * n + 1))
            t2 = Decimal(4) * sign / (Decimal(239) ** (2 * n + 1) * (2 * n + 1))
            s += t1 - t2
        n += 1

def archimedes():
    """阿基米德递推：a₀=2√3（外切上界），b₀=3（内切下界）。
    a' = 2ab/(a+b)，b' = √(a'·b)。yield b_n（下界，误差单调递减）。"""
    a = 2 * Decimal(3).sqrt()
    b = Decimal(3)
    while True:
        yield b
        a2 = 2 * a * b / (a + b)
        b = (a2 * b).sqrt()
        a = a2

SEQ_FACTORIES = {"Archimedes": archimedes, "Machin": machin, "Leibniz": leibniz}

def scale_seq(seq, c):
    for x in seq:
        yield c * x

def add_seq(s1, s2):
    while True:
        yield next(s1) + next(s2)

def fmt(mu):
    return " ".join("   --" if v is None else f"{v:>5}" for v in mu)

def main():
    t0 = time.time()
    report = {"verdicts": {}, "tables": {}}
    print(f"=== 动态数学三缺口暴力推演（Decimal 80 位，k=1..{KMAX}）===")

    # ---- 经验模度主表 ----
    mus, steps = {}, {}
    for nm in ["Archimedes", "Machin", "Leibniz"]:
        mus[nm], steps[nm] = mu_of(SEQ_FACTORIES[nm]())
        print(f"[seq] {nm:<11} μ: {fmt(mus[nm])}  (迭代 {steps[nm]} 步)")
    report["tables"]["mu"] = mus
    report["tables"]["steps"] = steps

    # ---- 质量门槛（非判死）：单调不减 ----
    mono_ok = True
    for nm in mus:
        prev = -1
        for v in mus[nm]:
            if v is None:
                continue
            if v < prev:
                mono_ok = False
            prev = v
    report["verdicts"]["mono_threshold"] = mono_ok
    print(f"[门槛] 三序列 μ 单调不减: {'PASS' if mono_ok else 'FAIL'}")

    # ---- A 速率分离 + D-DYN-1 ----
    d1_alive = False
    ratios = []
    for i in range(KMAX):
        if mus["Leibniz"][i] is None or mus["Archimedes"][i] in (None, 0):
            ratios.append(None)
            continue
        r = Decimal(mus["Leibniz"][i]) / Decimal(mus["Archimedes"][i])
        ratios.append(float(r))
        if r > Decimal(2) ** (Decimal(i + 1) / 2):
            d1_alive = True
    report["tables"]["ratio_leib_arch"] = ratios
    report["verdicts"]["D-DYN-1"] = "ALIVE" if d1_alive else "DEAD"
    print(f"[A/D-DYN-1] μ_L/μ_A 是否曾超 2^(k/2): {'是 → 存活' if d1_alive else '否 → 判死'}")

    # ---- B Lipschitz 生成 + D-DYN-3（双口径）----
    # Lean T1 预测：f=2x（c=1）⟹ μ'(k)=μ(k+1)；f=x/2（c=−1）⟹ μ'(k)=μ(k−1)
    # 预注册原式：f=2x ⟹ μ'(k)=μ(k−1)、f=x/2 ⟹ μ'(k)=μ(k)（两条方向互换的笔误，如实对照报告）
    d3_correct_ok = True
    d3_prereg_viol = 0
    gen_tables = {}
    LEB_CAP = 1_300_000  # 莱布尼茨缩放序列上限，覆盖 k=1..20 的 μ(k+1)
    TWO_PI = 2 * PI
    HALF_PI = PI / 2
    for nm in ["Archimedes", "Machin"]:
        mu2, _ = mu_of(scale_seq(SEQ_FACTORIES[nm](), 2), target=TWO_PI)   # f=2x
        mu3, _ = mu_of(scale_seq(SEQ_FACTORIES[nm](), Decimal(1) / 2), target=HALF_PI)  # f=x/2
        gen_tables[nm] = {"f2x": [(mu2[i], mus[nm][i + 1] if i + 1 < KMAX else None) for i in range(KMAX)],
                          "fhalf": [(mu3[i], mus[nm][i - 1] if i >= 1 else None) for i in range(KMAX)]}
        for i in range(KMAX):
            pred2 = mus[nm][i + 1] if i + 1 < KMAX else None
            if mu2[i] is not None and pred2 is not None and mu2[i] != pred2:
                d3_correct_ok = False
            if i >= 1 and mu3[i] is not None and mus[nm][i - 1] is not None and mu3[i] != mus[nm][i - 1]:
                d3_correct_ok = False
            # 预注册原式口径：f=2x 时 μ'(k) vs μ(k−1)
            if i >= 1 and mu2[i] is not None and mus[nm][i - 1] is not None and mu2[i] > mus[nm][i - 1]:
                d3_prereg_viol += 1
    # 莱布尼茨：缩放序列限步数，只核对 pred 已知的 k
    mu2L, _ = mu_of(scale_seq(SEQ_FACTORIES["Leibniz"](), 2), target=TWO_PI, cap_n=LEB_CAP)
    mu3L, _ = mu_of(scale_seq(SEQ_FACTORIES["Leibniz"](), Decimal(1) / 2), target=HALF_PI, cap_n=LEB_CAP)
    gen_tables["Leibniz"] = {"f2x": [(mu2L[i], mus["Leibniz"][i + 1] if i + 1 < KMAX else None) for i in range(KMAX)],
                             "fhalf": [(mu3L[i], mus["Leibniz"][i - 1] if i >= 1 else None) for i in range(KMAX)]}
    for i in range(KMAX):
        pred2 = mus["Leibniz"][i + 1] if i + 1 < KMAX else None
        if mu2L[i] is not None and pred2 is not None and mu2L[i] != pred2:
            d3_correct_ok = False
        if i >= 1 and mu3L[i] is not None and mus["Leibniz"][i - 1] is not None and mu3L[i] != mus["Leibniz"][i - 1]:
            d3_correct_ok = False
        if i >= 1 and mu2L[i] is not None and mus["Leibniz"][i - 1] is not None and mu2L[i] > mus["Leibniz"][i - 1]:
            d3_prereg_viol += 1
    report["tables"]["gen_f2x"] = gen_tables
    report["verdicts"]["D-DYN-3_corrected"] = "ALIVE" if d3_correct_ok else "DEAD"
    report["verdicts"]["D-DYN-3_prereg_literal_violations"] = d3_prereg_viol
    print(f"[B/D-DYN-3] 修正式 μ'(k)=μ(k+1): {'PASS → 存活' if d3_correct_ok else 'FAIL → 判死'}")
    print(f"[B/D-DYN-3] 预注册原式 μ'(k)=μ(k−1): {d3_prereg_viol} 例违反（方向笔误所致，见报告）")

    # ---- C 加法 max 公式 + D-DYN-2 ----
    # RHS 需要 μ_L(k+1)、μ_M(k+1)，故两条序列都算到 k=KMAX+1 档
    mu_L_ext, _ = mu_of(SEQ_FACTORIES["Leibniz"](), kmax=KMAX + 1)
    mu_M_ext, _ = mu_of(SEQ_FACTORIES["Machin"](), kmax=KMAX + 1)
    mu_sum, _ = mu_of(add_seq(SEQ_FACTORIES["Leibniz"](), SEQ_FACTORIES["Machin"]()), target=TWO_PI)
    d2_ok = True
    add_rows = []
    for i in range(KMAX):
        r1, r2 = mu_L_ext[i + 1], mu_M_ext[i + 1]
        cand = [x for x in (r1, r2) if x is not None]
        rhs = max(cand) if cand else None
        lhs = mu_sum[i]
        ok = (lhs is not None and rhs is not None and lhs <= rhs)
        if not ok:
            d2_ok = False
        add_rows.append((i + 1, lhs, rhs, ok))
    report["tables"]["add_max"] = add_rows
    report["verdicts"]["D-DYN-2"] = "ALIVE" if d2_ok else "DEAD"
    print(f"[C/D-DYN-2] μ_sum(k) ≤ max(μ_L(k+1), μ_M(k+1)): {'PASS → 存活' if d2_ok else 'FAIL → 判死'}")

    # ---- D 丢结构量化：两两速率比 ----
    pair_tables = {}
    for a, b in [("Leibniz", "Archimedes"), ("Leibniz", "Machin"), ("Machin", "Archimedes")]:
        rows = []
        for i in range(KMAX):
            va, vb = mus[a][i], mus[b][i]
            if va is None or vb in (None, 0):
                rows.append(None)
            else:
                rows.append(round(float(Decimal(va) / Decimal(vb)), 2))
        pair_tables[f"{a}/{b}"] = rows
    report["tables"]["pair_ratios"] = pair_tables
    for kk, vv in pair_tables.items():
        print(f"[D] {kk}: {vv}")

    report["elapsed_sec"] = round(time.time() - t0, 1)
    with open("dyn_report.json", "w") as f:
        json.dump(report, f, ensure_ascii=False, indent=1, default=str)
    print(f"\n[done] {report['elapsed_sec']}s，报告写入 dyn_report.json")

if __name__ == "__main__":
    main()
