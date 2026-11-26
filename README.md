# Complete Classification of Positive-Slope Relative-Bound Equiangular Line Families, Exact Fixed-Angle Thresholds, and Consecutive-Dimension Extensions

**Author:** Lluis Eriksson  
**Date:** November 26, 2026  
**Target:** V. Djaljapayan, Z.-Q. Liao, and W.-H. Yu, *Real Equiangular Lines in Dimensions 18–20 and Sharp Fixed-Angle Bounds* (`arXiv:2611.34855v1`, Section 5)  
**Standard:** `AIRR-FOUNDER-1.0` (MIT for code/Lean/certificates; CC-BY-4.0 for manuscript/figures)

## Summary of Main Breakthroughs
1. **Theorem 1 (Complete Classification of Positive-Slope Relative-Bound Seeds):** Proves $M/b = k(a+1)/(k+a)$ and the exact linear-in-$a$ criterion $L_k > M/b \iff a < s + s(s+1)/(k^2 - s - 1)$ ($s = \sqrt{k+3}$), classifying all nontrivial integer relative-bound seeds with positive Bukh–Cox slope: **exactly $k \in \{3, 5, 6, 7\}$ for $a = 3$** and **exclusively $k \in \{a^2 - 3, a^2 - 2\}$ for every odd $a \ge 5$**. Proves the exact rational constant $L_{a^2-3} = \frac{(a^2-2)(a+1)}{(a-1)(a+2)}$ and exact rational slope $\frac{a(a+1)}{(a-1)(a+2)(a^2+a-3)}$.
2. **Theorem 2 (Exact Alternating Bound, Seed-Eigenvector Extension, Six Sharp Families & Zero-Gap Contact):** Proves $\lambda_{\mathrm{alt}}(A) \in \{-3,-2,-1,0,1\}$ (sharpening $Q-2r$ to $Q-6$), replaces $r < t$ with $r \le b-1$, and constructs explicit $\{\pm 1\}^M$ seed eigenvectors $Sv = -av$ enabling odd-$t$ repetitions with constant Schur ratio $\rho = k/a$. Yields **four brand-new infinite families** missed by DLY ($k=3$: $q \ge 7$; $k=5$: $q \ge 155$, $q \ge 11$ for $q \equiv 3 \bmod 4$; $k=6$: $q \ge 161$, $q \ge 89$ for $q \equiv 1 \bmod 4$; $k=22$: $q \ge 8643$), sharpens both DLY Theorem 5.1 thresholds ($k=7$: `319 -> 245`; $k=23$: `5599 -> 5267`), and discovers exact zero-gap adjacent contact $d_+^{(6)}+1 = d_-^{(7)}$ ($10 \mid Q$) and $d_+^{(22)}+1 = d_-^{(23)}$ ($112 \mid Q$, with single-point $+2$ jump for all $56 \mid Q$).
3. **Theorem 3 (Consecutive-Dimension Extensions Beyond Bukh–Cox):** Upgrades DLY Theorem 5.2 (symmetric conference matrices) from a single dimension $d = mt - m/2$ to an entire consecutive interval of length $(\sqrt{m^2+2m}-m)t + O(1)$ for every even $t \ge 2$; generalizes DLY Proposition 5.3 to infinite $s \in \{2, 3\}$ relative-bound block windows for every odd $q \ge 5$ (catching exact Pell jumps at $q=15, d=25$ and $q=35, d=49$) and proves an exact $s \ge 4$ impossibility barrier for all nontrivial ($s \ge 2$) block constructions.

## Verification & Replay
```bash
cd lean && lake build
cd .. && python verification/verify_paper106.py
pytest -q tests/test_verify_paper106.py
```
- **Lean 4.35.0:** 18/18 theorems, `0 sorry`, `0 Classical.choice`, `0 custom axioms`, `0 warnings`.
- **Zero-Float Certificates:** 16/16 SHA-256 certificates (`MANIFEST.json` SHA-256: `93038294e7f4888f57b2b86fe3fbb23c9863f1d4b3233609b3a167c434668763`).
- **Tests:** 56/56 adversarial pytest checks passing.
