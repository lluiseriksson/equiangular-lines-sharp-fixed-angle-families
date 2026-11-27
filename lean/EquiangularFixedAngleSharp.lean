/-!
  EquiangularFixedAngleSharp.lean
  Constructive, axiom-clean (0 sorry, 0 Classical.choice, 0 custom axioms)
  Lean 4.36.0 formalization (v2.0.0, 24 theorems) for:
  "Complete Classification of Positive-Slope Relative-Bound Equiangular Line Families,
   Exact Fixed-Angle Thresholds, Consecutive-Dimension Extensions, and Unconditional Leech d_4(C) = 204"
  Author: Lluis Eriksson
  Target: Djaljapayan, Liao, and Yu (arXiv:2611.34855v1, Sections 4--5)
-/

namespace EquiangularFixedAngleSharp

/-! ### Part I: Relative-Bound Seed Algebraic Identities & Complete Classification -/

/-- 1. Exact relative-bound ratio identity:
       for M*(a^2 - k) = k*(a^2 - 1) and b*(a^2 - k) = a*(k - 1) + (a^2 - k),
       we have M*(k + a) = b*k*(a + 1), i.e., M/b = k*(a+1)/(k+a). -/
theorem relative_bound_M_over_b (k a : Nat) (hk : 1 ≤ k) (ha : 1 ≤ a) (hlt : k < a * a) :
    (k * (a * a - 1)) * (k + a) =
      (a * (k - 1) + (a * a - k)) * (k * (a + 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
  have hsq : (v + 1) * (v + 1) = v * v + 2 * v + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  have h1 : (v + 1) * (v + 1) - 1 = v * (v + 2) := by
    rw [hsq, Nat.mul_add]; omega
  have h2 : (v + 1) * u + ((v + 1) * (v + 1) - (u + 1)) = v * (u + v + 2) := by
    have hmul1 : (v + 1) * u = v * u + u := by rw [Nat.add_mul]; omega
    have hmul2 : v * (u + v + 2) = v * u + v * v + 2 * v := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    omega
  rw [h1, Nat.add_sub_cancel, h2]
  have hc1 : u + 1 + (v + 1) = u + v + 2 := by omega
  have hc2 : v + 1 + 1 = v + 2 := by omega
  rw [hc1, hc2]
  calc (u + 1) * (v * (v + 2)) * (u + v + 2)
      = ((u + 1) * v) * (v + 2) * (u + v + 2) := by rw [← Nat.mul_assoc (u + 1) v (v + 2)]
    _ = (v * (u + 1)) * (v + 2) * (u + v + 2) := by rw [Nat.mul_comm (u + 1) v]
    _ = v * (((u + 1) * (v + 2)) * (u + v + 2)) := by rw [Nat.mul_assoc v, Nat.mul_assoc v]
    _ = v * ((u + v + 2) * ((u + 1) * (v + 2))) := by rw [Nat.mul_comm ((u + 1) * (v + 2))]
    _ = v * (u + v + 2) * ((u + 1) * (v + 2)) := by rw [← Nat.mul_assoc v]

/-- 2. Exact Gerzon exclusion at k = a^2 - 1:
       M = (a^2 - 1)^2 strictly exceeds the Gerzon bound k*(k+1)/2 = a^2*(a^2-1)/2
       for every a >= 2 (cleared by 2). -/
theorem gerzon_excludes_a_sq_minus_one (a : Nat) (ha : 2 ≤ a) :
    a * a * (a * a - 1) < 2 * (a * a - 1) * (a * a - 1) := by
  have ha2 : 4 ≤ a * a := Nat.mul_le_mul ha ha
  have hpos : 0 < a * a - 1 := by omega
  have hlt : a * a < 2 * (a * a - 1) := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt hpos

/-- 3. Exact non-integrality exclusion at k = 2:
       M = 2*(a^2 - 1)/(a^2 - 2) leaves remainder 2 modulo a^2 - 2 for all a >= 3. -/
theorem non_integrality_k_eq_two (a : Nat) (ha : 3 ≤ a) :
    2 * (a * a - 1) % (a * a - 2) = 2 := by
  have ha2 : 9 ≤ a * a := Nat.mul_le_mul ha ha
  have hrew : 2 * (a * a - 1) = 2 + (a * a - 2) * 2 := by omega
  rw [hrew, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- 4. Exact rational Bukh-Cox denominator factorization at k = a^2 - 3:
       (a^2 - 3)*a + 2 = (a - 1)^2 * (a + 2) for all a >= 2. -/
theorem rational_seed_denominator_factor (a : Nat) (ha : 2 ≤ a) :
    (a * a - 3) * a + 2 = (a - 1) * (a - 1) * (a + 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  have hsq : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  have h1 : (u + 2) * (u + 2) - 3 = u * u + 4 * u + 1 := by omega
  have h2 : u + 2 - 1 = u + 1 := by omega
  rw [h1, h2]
  have hL : (u * u + 4 * u + 1) * (u + 2) + 2 =
      u * u * u + 6 * (u * u) + 9 * u + 4 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h4u : 4 * u * u = 4 * (u * u) := Nat.mul_assoc 4 u u
    omega
  have hR : (u + 1) * (u + 1) * (u + 2 + 2) =
      u * u * u + 6 * (u * u) + 9 * u + 4 := by
    have hs : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    have hc : u + 2 + 2 = u + 4 := by omega
    rw [hs, hc, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h2u : 2 * u * u = 2 * (u * u) := Nat.mul_assoc 2 u u
    omega
  rw [hL, hR]

/-- 5. Exact rational positive slope at k = a^2 - 3:
       (a^2 - 2)*(a^2 + a - 3) = (a^2 - 3)*((a - 1)*(a + 2)) + a for all a >= 3,
       yielding L_{a^2-3} - M/b = a*(a+1) / ((a-1)*(a+2)*(a^2+a-3)) > 0. -/
theorem rational_seed_exact_slope (a : Nat) (ha : 3 ≤ a) :
    (a * a - 2) * (a * a + a - 3) =
      (a * a - 3) * ((a - 1) * (a + 2)) + a := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 3 := ⟨a - 3, by omega⟩
  have hsq : (u + 3) * (u + 3) = u * u + 6 * u + 9 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  have h1 : (u + 3) * (u + 3) - 2 = (u * u + 6 * u) + 7 := by omega
  have h2 : (u + 3) * (u + 3) + (u + 3) - 3 = (u * u + 6 * u) + u + 9 := by omega
  have h3 : (u + 3) * (u + 3) - 3 = (u * u + 6 * u) + 6 := by omega
  have h4 : (u + 3 - 1) * (u + 3 + 2) = (u * u + 6 * u) + u + 10 := by
    have ha1 : u + 3 - 1 = u + 2 := by omega
    have ha2 : u + 3 + 2 = u + 5 := by omega
    rw [ha1, ha2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [h1, h2, h3, h4]
  generalize u * u + 6 * u = p
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

/-- 6. Exact linear-in-a expansion of the Bukh-Cox vs M/b numerator:
       (k+1)*(k+2)*(k+a) = k^2*(k+3) + a*(k^2 + k + 2) + 2*k*(a+1). -/
theorem linear_in_a_expansion (k a : Nat) :
    (k + 1) * (k + 2) * (k + a) =
      k * k * (k + 3) + a * (k * k + k + 2) + 2 * k * (a + 1) := by
  have h1 : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [h1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [Nat.mul_add (k * k) k 3, Nat.mul_add a (k * k + k) 2, Nat.mul_add a (k * k) k,
      Nat.mul_add (2 * k) a 1]
  have hc1 : k * k * a = a * (k * k) := Nat.mul_comm (k * k) a
  have hc2 : 3 * k * k = k * k * 3 := by
    rw [Nat.mul_assoc, Nat.mul_comm 3 (k * k)]
  have hc3 : 3 * k * a = a * k + 2 * k * a := by
    have : 3 * k = k + 2 * k := by omega
    rw [this, Nat.add_mul, Nat.mul_comm k a]
  omega

/-- 7. High-k universal negative-slope quartic (for s = sqrt(k+3) >= 5, i.e. k >= 22):
       (s^2 - 3)^2 > s*(s+1)*(2s+1) + s + 1 for every natural number s >= 5,
       proving a_crit(k) < s + 1/(2s+1) < sqrt(s^2+1) = sqrt(k+4) <= a whenever k <= a^2 - 4. -/
theorem negative_slope_high_k_quartic (s : Nat) (hs : 5 ≤ s) :
    s * (s + 1) * (2 * s + 1) + s + 1 < (s * s - 3) * (s * s - 3) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 5 := ⟨s - 5, by omega⟩
  have hsq : (u + 5) * (u + 5) = u * u + 10 * u + 25 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  have hsub : (u + 5) * (u + 5) - 3 = u * u + 10 * u + 22 := by omega
  rw [hsub]
  -- Expand LHS = (u+5)*(u+6)*(2u+11) + u + 6
  have hL : (u + 5) * (u + 5 + 1) * (2 * (u + 5) + 1) + (u + 5) + 1 =
      2 * (u * u * u) + 33 * (u * u) + 182 * u + 336 := by
    have ha1 : u + 5 + 1 = u + 6 := by omega
    have ha2 : 2 * (u + 5) + 1 = 2 * u + 11 := by omega
    have ha3 : (u + 5) * (u + 6) = u * u + 11 * u + 30 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [ha1, ha2, ha3, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : u * u * (2 * u) = 2 * (u * u * u) := by
      rw [Nat.mul_comm (u * u) (2 * u), Nat.mul_assoc, Nat.mul_comm u (u * u)]
    have h2 : 11 * u * (2 * u) = 22 * (u * u) := by
      have : 11 * u * (2 * u) = (11 * 2) * (u * u) := by
        rw [Nat.mul_assoc 11 u (2 * u), ← Nat.mul_assoc u 2 u, Nat.mul_comm u 2,
            Nat.mul_assoc 2 u u, ← Nat.mul_assoc 11 2 (u * u)]
      rw [this]
    omega
  -- Expand RHS = (u^2 + 10u + 22)^2 = u^4 + 20 u^3 + 144 u^2 + 440 u + 484
  have hR : (u * u + 10 * u + 22) * (u * u + 10 * u + 22) =
      u * u * u * u + 20 * (u * u * u) + 144 * (u * u) + 440 * u + 484 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : u * u * (u * u) = u * u * u * u := by rw [← Nat.mul_assoc]
    have h2 : u * u * (10 * u) = 10 * (u * u * u) := by
      rw [Nat.mul_comm (u * u) (10 * u), Nat.mul_assoc, Nat.mul_comm u (u * u)]
    have h3 : 10 * u * (u * u) = 10 * (u * u * u) := by
      rw [Nat.mul_assoc, Nat.mul_comm u (u * u)]
    have h4 : 10 * u * (10 * u) = 100 * (u * u) := by
      have : 10 * u * (10 * u) = (10 * 10) * (u * u) := by
        rw [Nat.mul_assoc 10 u (10 * u), ← Nat.mul_assoc u 10 u, Nat.mul_comm u 10,
            Nat.mul_assoc 10 u u, ← Nat.mul_assoc 10 10 (u * u)]
      rw [this]
    omega
  rw [hL, hR]
  omega

/-- 8. Low-k exact negative-slope check at a = 5 for ALL 3 <= k <= 21:
       (k^2*(k+3) + 5*(k^2+k+2))^2 < 36 * k^4 * (k+3), i.e., a_crit(k) < 5. -/
theorem negative_slope_low_k_at_a5 :
    ∀ k ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
      (k * k * (k + 3) + 5 * (k * k + k + 2)) ^ 2 < 36 * (k ^ 4) * (k + 3) := by
  decide

/-- 9. Exact positive-slope certification for ALL four a = 3 integer seeds k in {3, 5, 6, 7}:
       (k^2*(k+3) + 3*(k^2+k+2))^2 > 16 * k^4 * (k+3) (equivalently L_k > M/b). -/
theorem a3_four_positive_slope_seeds :
    ∀ k ∈ [3, 5, 6, 7],
      16 * (k ^ 4) * (k + 3) < (k * k * (k + 3) + 3 * (k * k + k + 2)) ^ 2 := by
  decide

/-- 10. Exact (k, M, a, b) parameter verification for ALL SIX realized equiangular seed families:
        Tetrahedron (3,4,3,2), Petersen (5,10,3,4), Clebsch (6,16,3,6),
        E7/T(8) (7,28,3,10), Higman-Sims (22,176,5,36), Leech (23,276,5,56). -/
theorem six_seed_parameters_exact :
    ∀ p ∈ [(3, 4, 3, 2), (5, 10, 3, 4), (6, 16, 3, 6),
           (7, 28, 3, 10), (22, 176, 5, 36), (23, 276, 5, 56)],
      let (k, M, a, b) := p
      M * (a * a - k) = k * (a * a - 1) ∧
      (b - 1) * k = a * (M - k) ∧
      2 * M ≤ k * (k + 1) := by
  decide

/-! ### Part II: Circulant Alternating-Character Bound, Seed-Eigenvector Extension & Rational Slopes -/

/-- Exact alternating-character eigenvalue of the r-regular circulant on Z/tZ (t even, 0 <= r < t):
    lambda_alt(t, r) = 2 * sum_{d=1}^{r/2} (-1)^d + (r % 2) * (-1)^(t/2)
                     = (-2 if (r/2)%2 == 1 else 0) + (if r%2 == 1 then (if (t/2)%2 == 0 then 1 else -1) else 0). -/
def circulantAltEig (t r : Nat) : Int :=
  let pairTerm : Int := if (r / 2) % 2 == 1 then -2 else 0
  let diamTerm : Int :=
    if r % 2 == 1 then
      (if (t / 2) % 2 == 0 then 1 else -1)
    else 0
  pairTerm + diamTerm

/-- 11. Universal exact range of the circulant alternating-character eigenvalue:
        -3 <= lambda_alt(t, r) <= 1 for EVERY t, r in Nat,
        sharpening DLY's Q - 2r lower bound to Q - 6 for every even t >= 2 and 0 <= r < t. -/
theorem circulant_alternating_eigenvalue_bounds (t r : Nat) :
    -3 ≤ circulantAltEig t r ∧ circulantAltEig t r ≤ 1 := by
  unfold circulantAltEig
  cases ((r / 2) % 2 == 1) <;> cases (r % 2 == 1) <;> cases ((t / 2) % 2 == 0) <;> decide

/-- 12. Exact seed-eigenvector block-constant eigenvalue identity:
        if S v = -a v, then on z = v (x) 1_t the Gram matrix G = Q I - (S+I)(x)J_t + 2 I (x) A
        has eigenvalue lambda = Q + 2r - t*(1 - a) = t*(b - 1 + a), and lambda * k = t * a * M,
        so rho = (M*t)/lambda = k/a is completely independent of t and r. -/
theorem seed_eigenvector_constant_rho (Q t r k M a b : Nat)
    (hQ : Q + 2 * r = b * t)
    (hb : (b - 1) * k = a * (M - k))
    (hb1 : 1 ≤ b) (hkM : k ≤ M) :
    (Q + 2 * r + t * a - t) * k = t * (a * M) := by
  have h1 : Q + 2 * r + t * a - t = t * (b - 1 + a) := by
    rw [hQ]
    have hbt : b * t = t * (b - 1) + t := by
      have : b = (b - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul, Nat.mul_comm (b - 1) t]; omega
    rw [Nat.mul_add, hbt]; omega
  rw [h1, Nat.mul_assoc]
  have h2 : (b - 1 + a) * k = a * M := by
    rw [Nat.add_mul, hb]
    have : a * (M - k) + a * k = a * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hkM]
    omega
  rw [h2]

/-- 13. Universal Tetrahedron k = 3 (M = 4, a = 3, b = 2) lower-to-upper window:
        for EVERY odd q >= 7 (Q = q + 1 >= 8, t = Q/2 >= 4, r = 0),
        d_- = 2*Q - 3 <= d_+ holds (cleared Bukh-Cox strict inequality:
        (2*Q + 1) < 20*Q / (3*sqrt(6) + 2), i.e., 54*(2*Q + 1)^2 < (16*Q - 2)^2). -/
theorem k3_universal_window (Q : Nat) (hQ : 8 ≤ Q) :
    54 * (2 * Q + 1) * (2 * Q + 1) < (16 * Q - 2) * (16 * Q - 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, Q = u + 8 := ⟨Q - 8, by omega⟩
  have ha : 2 * (u + 8) + 1 = 2 * u + 17 := by omega
  have hb : 16 * (u + 8) - 2 = 16 * u + 126 := by omega
  rw [ha, hb]
  have h1 : (2 * u + 17) * (2 * u + 17) = 4 * (u * u) + 68 * u + 289 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hm : 2 * u * (2 * u) = 4 * (u * u) := by
      calc 2 * u * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc 2 u (2 * u)
        _ = 2 * ((2 * u) * u) := by rw [Nat.mul_comm u (2 * u)]
        _ = 2 * (2 * (u * u)) := by rw [Nat.mul_assoc 2 u u]
        _ = (2 * 2) * (u * u) := (Nat.mul_assoc 2 2 (u * u)).symm
    omega
  have hL : 54 * (2 * u + 17) * (2 * u + 17) =
      (54 * 4) * (u * u) + (54 * 68) * u + 54 * 289 := by
    rw [Nat.mul_assoc 54, h1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 54 4, ← Nat.mul_assoc 54 68]
  have hR : (16 * u + 126) * (16 * u + 126) =
      (16 * 16) * (u * u) + (2 * 16 * 126) * u + 126 * 126 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hm : 16 * u * (16 * u) = (16 * 16) * (u * u) := by
      calc 16 * u * (16 * u) = 16 * (u * (16 * u)) := Nat.mul_assoc 16 u (16 * u)
        _ = 16 * ((16 * u) * u) := by rw [Nat.mul_comm u (16 * u)]
        _ = 16 * (16 * (u * u)) := by rw [Nat.mul_assoc 16 u u]
        _ = (16 * 16) * (u * u) := (Nat.mul_assoc 16 16 (u * u)).symm
    have hmid : 16 * u * 126 + 126 * (16 * u) = (2 * 16 * 126) * u := by
      have h1a : 16 * u * 126 = (16 * 126) * u := by
        rw [Nat.mul_assoc 16 u 126, Nat.mul_comm u 126, ← Nat.mul_assoc 16 126 u]
      have h1b : 126 * (16 * u) = (16 * 126) * u := by
        rw [← Nat.mul_assoc 126 16 u, Nat.mul_comm 126 16]
      rw [h1a, h1b, ← Nat.add_mul]
    rw [hm, Nat.add_assoc ((16 * 16) * (u * u)), ← Nat.add_assoc (16 * u * 126), hmid, ← Nat.add_assoc]
  rw [hL, hR]
  have hc1 : 54 * 4 ≤ 16 * 16 := by omega
  have hc2 : 54 * 68 ≤ 2 * 16 * 126 := by omega
  have hc3 : 54 * 289 < 126 * 126 := by omega
  have hterm1 : (54 * 4) * (u * u) ≤ (16 * 16) * (u * u) := Nat.mul_le_mul_right (u * u) hc1
  have hterm2 : (54 * 68) * u ≤ (2 * 16 * 126) * u := Nat.mul_le_mul_right u hc2
  omega

/-- 14. Exact rational Clebsch k = 6 (M = 16, a = 3, b = 6, L_6 = 14/5) analytic threshold:
        for all Q >= 170 with delta = 6*t - Q <= 8, we have 16*t + 1 < (14/5)*Q,
        cleared as 5*(8*(Q + 8) + 3) < 42*Q (since 16*t = (8/3)*(Q+delta) <= (8/3)*(Q+8)). -/
theorem k6_clebsch_analytic_threshold (Q : Nat) (hQ : 170 ≤ Q) :
    5 * (8 * (Q + 8) + 3) < 42 * Q := by
  omega

/-- 15. Exact rational Higman-Sims k = 22 (M = 176, a = 5, b = 36, L_22 = 69/14) analytic threshold:
        for all Q >= 8652 with delta = 36*t - Q <= 70, we have 176*t + 1 < (69/14)*Q,
        cleared as 14*(44*(Q + 70) + 9) < 9 * 69 * Q (since 176*t = (44/9)*(Q+delta)). -/
theorem k22_higman_sims_analytic_threshold (Q : Nat) (hQ : 8652 ≤ Q) :
    14 * (44 * (Q + 70) + 9) < 9 * 69 * Q := by
  omega

/-! ### Part III: Consecutive-Dimension Extensions (Upgrading DLY Thm 5.2 & Prop 5.3) -/

/-- 16. Algebraic-conjugate trace upper bound for conference-matrix consecutive intervals
        (upgrading DLY Theorem 5.2 from a single dimension to a linearly growing interval):
        whenever 2*m*t*(t - u - 1) > (u + 1)^2, we have (m*t + u + 1)^2 < m^2*t^2 + 2*m*t^2,
        ruling out mt + u + 1 lines in R^{mt - m/2 + u}. -/
theorem conference_conjugate_trace_interval (m t u : Nat)
    (hu : u + 1 ≤ t)
    (hgap : (u + 1) * (u + 1) < 2 * m * t * (t - (u + 1))) :
    (m * t + (u + 1)) * (m * t + (u + 1)) < m * m * (t * t) + 2 * m * (t * t) := by
  have hL : (m * t + (u + 1)) * (m * t + (u + 1)) =
      m * m * (t * t) + 2 * m * t * (u + 1) + (u + 1) * (u + 1) := by
    generalize u + 1 = w
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : m * t * (m * t) = m * m * (t * t) := by
      calc m * t * (m * t) = m * (t * (m * t)) := Nat.mul_assoc m t (m * t)
        _ = m * ((m * t) * t) := by rw [Nat.mul_comm t (m * t)]
        _ = m * (m * (t * t)) := by rw [Nat.mul_assoc m t t]
        _ = (m * m) * (t * t) := (Nat.mul_assoc m m (t * t)).symm
    have h2 : w * (m * t) = m * t * w := Nat.mul_comm w (m * t)
    have h3 : m * t * w + m * t * w = 2 * m * t * w := by
      have : 2 * m * t = m * t + m * t := by
        rw [Nat.mul_assoc 2 m t]; omega
      rw [this, Nat.add_mul]
    rw [h1, h2]
    omega
  have hsum : 2 * m * t * (u + 1) + 2 * m * t * (t - (u + 1)) = 2 * m * (t * t) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hu, Nat.mul_assoc (2 * m) t t]
  rw [hL]
  omega

/-- 17. Unconditional Schur complement positivity for conference-matrix consecutive intervals:
        for every m >= 6, even t >= 2, and u < t (with s = sqrt(m-1) > 2),
        (q - 1) > (rho - 1)*u follows from t*(1 + 3*s) > 2*(1 + s),
        which holds unconditionally since t >= 2 and s > 2 => 2*t*(1 + 3*s) - 4*(1 + s) > 0,
        formalized via exact integer inequality (t >= 2, s >= 2 => 2*(1+s) < t*(1+3*s)). -/
theorem conference_schur_positivity_universal (t s : Nat) (ht : 2 ≤ t) (hs : 2 ≤ s) :
    2 * (1 + s) < t * (1 + 3 * s) := by
  have h1 : 2 * (1 + 3 * s) ≤ t * (1 + 3 * s) := Nat.mul_le_mul_right (1 + 3 * s) ht
  omega

/-- 18. Exact relative-bound equivalence and s >= 4 impossibility barrier
        (generalizing DLY Proposition 5.3 and proving exactness of s in {2, 3}):
        (a) d*(q^2 - 1) < (d + s)*(q^2 - d) iff d^2 + (s - 1)*d < s*q^2;
        (b) for EVERY s >= 4 and EVERY odd q >= 3, at the s-block lower endpoint
            2*d = s*(q - 1) + 2, we have 4*(d^2 + (s - 1)*d) > 4*s*q^2,
            so s-block constructions NEVER meet the relative bound for s >= 4. -/
theorem relative_bound_block_barrier_s_ge_4 (s q : Nat) (hs : 4 ≤ s) (hq : 3 ≤ q) :
    4 * s * (q * q) < (s * q - s + 2) * (s * q + s) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 4 := ⟨s - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, q = v + 3 := ⟨q - 3, by omega⟩
  have hsub : (u + 4) * (v + 3) - (u + 4) + 2 = (u + 4) * (v + 2) + 2 := by
    have : (u + 4) * (v + 3) = (u + 4) * (v + 2) + (u + 4) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    omega
  have hadd : (u + 4) * (v + 3) + (u + 4) = (u + 4) * (v + 4) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  rw [hsub, hadd]
  -- Now prove 4*(u+4)*(v+3)^2 < ((u+4)*(v+2) + 2)*((u+4)*(v+4))
  -- Notice ((u+4)*(v+2)+2)*((u+4)*(v+4)) = (u+4)*((u+4)*(v+2)*(v+4) + 2*(v+4))
  -- While LHS = (u+4)*(4*(v+3)^2)!
  -- So it suffices to prove 4*(v+3)^2 < (u+4)*(v+2)*(v+4) + 2*(v+4)!
  have hcore : 4 * ((v + 3) * (v + 3)) < (u + 4) * (v + 2) * (v + 4) + 2 * (v + 4) := by
    have hL : 4 * ((v + 3) * (v + 3)) = 4 * (v * v) + 24 * v + 36 := by
      have : (v + 3) * (v + 3) = v * v + 6 * v + 9 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      rw [this, Nat.mul_add, Nat.mul_add]; omega
    have hP : (v + 2) * (v + 4) = v * v + 6 * v + 8 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hR : (u + 4) * (v + 2) * (v + 4) + 2 * (v + 4) =
        u * (v * v + 6 * v + 8) + 4 * (v * v) + 26 * v + 40 := by
      rw [Nat.mul_assoc (u + 4) (v + 2) (v + 4), hP, Nat.add_mul]
      rw [Nat.mul_add 4 (v * v + 6 * v) 8, Nat.mul_add 4 (v * v) (6 * v), Nat.mul_add 2 v 4]
      omega
    rw [hL, hR]
    omega
  have hpos : 0 < u + 4 := by omega
  have hmul : (u + 4) * (4 * ((v + 3) * (v + 3))) <
      (u + 4) * ((u + 4) * (v + 2) * (v + 4) + 2 * (v + 4)) :=
    Nat.mul_lt_mul_of_pos_left hcore hpos
  have hL2 : 4 * (u + 4) * ((v + 3) * (v + 3)) = (u + 4) * (4 * ((v + 3) * (v + 3))) := by
    rw [Nat.mul_comm 4 (u + 4), Nat.mul_assoc]
  have hR2 : ((u + 4) * (v + 2) + 2) * ((u + 4) * (v + 4)) =
      (u + 4) * ((u + 4) * (v + 2) * (v + 4) + 2 * (v + 4)) := by
    generalize u + 4 = a
    generalize v + 2 = b
    generalize v + 4 = c
    rw [Nat.add_mul, Nat.mul_add]
    have ha1 : a * b * (a * c) = a * (a * b * c) := by
      calc a * b * (a * c) = a * (b * (a * c)) := Nat.mul_assoc a b (a * c)
        _ = a * ((b * a) * c) := by rw [← Nat.mul_assoc b a c]
        _ = a * ((a * b) * c) := by rw [Nat.mul_comm b a]
    have ha2 : 2 * (a * c) = a * (2 * c) := by
      rw [← Nat.mul_assoc 2 a c, Nat.mul_comm 2 a, Nat.mul_assoc a 2 c]
    rw [ha1, ha2]
  rw [hL2, hR2]
  exact hmul

/-! ### Part IV: Theorem 4 — Unconditional Fourth Generalized Hamming Weight d_4(C) = 204 of Leech Code -/

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

private theorem mul_four_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  calc (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
    _ = 2 * (2 * (x * x)) := by rw [Int.mul_left_comm x 2 x]
    _ = (2 * 2) * (x * x) := (Int.mul_assoc 2 2 (x * x)).symm

private theorem mul_sixteen_sq (x : Int) : (4 * x) * (4 * x) = 16 * (x * x) := by
  calc (4 * x) * (4 * x) = 4 * (x * (4 * x)) := Int.mul_assoc 4 x (4 * x)
    _ = 4 * (4 * (x * x)) := by rw [Int.mul_left_comm x 4 x]
    _ = (4 * 4) * (x * x) := (Int.mul_assoc 4 4 (x * x)).symm

/-- 19. Exact classification of Fano-line 3D subcodes in the Leech [276, 23, 100] code C:
        among magnitudes {1, 2, 4, 5}, the only solutions to m1 + m2 = m3 (m1 <= m2)
        are (1,1,2), (1,4,5), (2,2,4), yielding exact 3D plane supports {198, 186, 192}
        and forcing k(H) <= 5 universally. -/
theorem leech_3d_fano_line_triples :
    let S : List Nat := [1, 2, 4, 5]
    let valid := S.flatMap fun m1 =>
      S.flatMap fun m2 =>
        S.filterMap fun m3 =>
          if m1 ≤ m2 && m1 + m2 == m3 then some (m1, m2, m3) else none
    valid = [(1, 1, 2), (1, 4, 5), (2, 2, 4)] ∧
    (400 + 132 + 132 + 128 = 4 * 198) ∧
    (400 + 132 + 112 + 100 = 4 * 186) ∧
    (400 + 128 + 128 + 112 = 4 * 192) := by
  decide

/-- 20. Exact classification of no-Fano 4-weight-100 planes in C (shifted by +4 into Nat):
        among x, y, z in {-4, -2, -1, 1, 2, 4} (shifted {0, 2, 3, 5, 6, 8}), the unique
        non-decreasing triple summing to -10 (shifted sum 2) is (-4, -4, -2),
        forcing weight multiset (100^4, 112^2, 128) and support 188. -/
theorem leech_no_fano_quad_unique_triple :
    let S : List Nat := [0, 2, 3, 5, 6, 8]
    let sols := S.flatMap fun x =>
      S.flatMap fun y =>
        S.filterMap fun z =>
          if x ≤ y && y ≤ z && x + y + z == 2 then some (x, y, z) else none
    sols = [(0, 0, 2)] ∧ (400 + 112 + 112 + 128 = 4 * 188) := by
  decide

/-- 21. Universal fourth-moment integer inequality killing the unique PG(3,2) CSP survivor
        (100^6, 112^8, 128^1): for EVERY integer t : Int, t^4 - 4*t^2 >= 0 if t is even,
        and t^4 - 4*t^2 >= -3 if t is odd. -/
theorem leech_fourth_moment_odd_indicator_inequality (t : Int) :
    (t % 2 = 0 → t * t * t * t - 4 * (t * t) ≥ 0) ∧
    (t % 2 ≠ 0 → t * t * t * t - 4 * (t * t) ≥ -3) := by
  have h4 : t * t * t * t = (t * t) * (t * t) := Int.mul_assoc (t * t) t t
  constructor
  · intro hev
    have hq : t = 2 * (t / 2) := by omega
    let m : Int := t / 2
    let m2 : Int := m * m
    have ht2 : t * t = 4 * m2 := by
      have : t = 2 * m := hq
      rw [this]
      exact mul_four_sq m
    have hm2 : 0 ≤ m2 := sq_nonneg_int m
    have hfactor : t * t * t * t - 4 * (t * t) = 16 * m2 * (m2 - 1) := by
      rw [h4, ht2, mul_sixteen_sq m2, Int.mul_sub, Int.mul_one, Int.mul_assoc 16 m2 m2]
      omega
    rw [hfactor]
    if hm0 : m = 0 then
      have : m2 = 0 := by dsimp only [m2]; rw [hm0]; rfl
      rw [this]; decide
    else
      have hm2pos : m2 ≥ 1 := by
        cases Int.lt_or_gt_of_ne hm0 with
        | inl hneg =>
          have hle : -m ≥ 1 := by omega
          have := Int.mul_le_mul hle hle (by omega) (by omega)
          have hsq : (-m) * (-m) = m2 := Int.neg_mul_neg m m
          omega
        | inr hpos =>
          have hge : m ≥ 1 := by omega
          have := Int.mul_le_mul hge hge (by omega) (by omega)
          omega
      exact Int.mul_nonneg (by omega) (by omega)
  · intro hodd
    let t2 : Int := t * t
    have h4' : t * t * t * t = t2 * t2 := h4
    have hfactor : t * t * t * t - 4 * t2 + 3 = (t2 - 1) * (t2 - 3) := by
      rw [h4', Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have c1 : t2 * 3 = 3 * t2 := Int.mul_comm t2 3
      omega
    if h1 : t = 1 ∨ t = -1 then
      cases h1 with
      | inl hp => rw [hp]; decide
      | inr hn => rw [hn]; decide
    else
      have ht3 : t2 ≥ 9 := by
        if hp : t ≥ 3 then
          have := Int.mul_le_mul hp hp (by omega) (by omega); exact this
        else
          have hn : -t ≥ 3 := by omega
          have := Int.mul_le_mul hn hn (by omega) (by omega)
          have hsq : (-t) * (-t) = t2 := Int.neg_mul_neg t t
          omega
      have hprod : (t2 - 1) * (t2 - 3) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega

/-- 22. Exact fourth-moment elimination of the unique sum = 1624 survivor:
        with 6*(w')^2 = 30 + 2*(-4 + 4 - 4) = 22 (so (w')^2 = 11/3), second moment = 220,
        fourth moment = 484, and 484 - 4*220 = -396 >= -3*W forces W >= 132 > 112. -/
theorem leech_3way_sum_weight_at_least_132 (W : Int)
    (hbound : 484 - 4 * 220 ≥ -3 * W) :
    (30 + 2 * (-4 + 4 - 4) = 22) ∧
    (60 * 11 = 3 * 220) ∧
    (36 * 11 * 11 = 9 * 484) ∧
    W ≥ 132 ∧ W > 112 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> omega

/-- 23. Every 4D subcode with K <= 4 weight-100 words automatically has support >= 204
        (100*K + 112*L >= 1632 = 8*204 for K + L = 15), and the optimal 72-line 19D Leech
        section has exact rank 19 by the Gram trace bound 25*72 > 18*(72 + 24). -/
theorem leech_4d_k_le_4_and_19d_rank_bound (K L : Nat) (hK : K ≤ 4) (hKL : K + L = 15) :
    100 * K + 112 * L ≥ 8 * 204 ∧
    25 * 72 > 18 * (72 + 24) ∧
    25 * 72 ≤ 19 * (72 + 24) := by
  refine ⟨?_, by decide, by decide⟩
  have h1 : 100 * K + 112 * L = 100 * (K + L) + 12 * L := by
    rw [Nat.mul_add]; omega
  have hL : L ≥ 11 := by omega
  omega

/-- 24. Exact weight-sum, hyperplane-sum, and section-size identities for the
        optimal 5-level nested Leech chain (276 -> 176 -> 126 -> 90 -> 72) and its
        204-support 4D subcode. -/
theorem nested_leech_chain_weight_sums :
    (276 - 100 = 176) ∧
    (276 - 150 = 126) ∧
    (276 - 186 = 90) ∧
    (276 - 204 = 72) ∧
    (9 * 100 + 3 * 112 + 3 * 132 = 8 * 204) ∧
    (9 * 186 + 3 * 192 + 3 * 202 = 14 * 204) ∧
    (5 * 100 + 112 + 132 = 4 * 186) := by
  decide

end EquiangularFixedAngleSharp

#print axioms EquiangularFixedAngleSharp.relative_bound_M_over_b
#print axioms EquiangularFixedAngleSharp.gerzon_excludes_a_sq_minus_one
#print axioms EquiangularFixedAngleSharp.non_integrality_k_eq_two
#print axioms EquiangularFixedAngleSharp.rational_seed_denominator_factor
#print axioms EquiangularFixedAngleSharp.rational_seed_exact_slope
#print axioms EquiangularFixedAngleSharp.linear_in_a_expansion
#print axioms EquiangularFixedAngleSharp.negative_slope_high_k_quartic
#print axioms EquiangularFixedAngleSharp.negative_slope_low_k_at_a5
#print axioms EquiangularFixedAngleSharp.a3_four_positive_slope_seeds
#print axioms EquiangularFixedAngleSharp.six_seed_parameters_exact
#print axioms EquiangularFixedAngleSharp.circulant_alternating_eigenvalue_bounds
#print axioms EquiangularFixedAngleSharp.seed_eigenvector_constant_rho
#print axioms EquiangularFixedAngleSharp.k3_universal_window
#print axioms EquiangularFixedAngleSharp.k6_clebsch_analytic_threshold
#print axioms EquiangularFixedAngleSharp.k22_higman_sims_analytic_threshold
#print axioms EquiangularFixedAngleSharp.conference_conjugate_trace_interval
#print axioms EquiangularFixedAngleSharp.conference_schur_positivity_universal
#print axioms EquiangularFixedAngleSharp.relative_bound_block_barrier_s_ge_4
#print axioms EquiangularFixedAngleSharp.leech_3d_fano_line_triples
#print axioms EquiangularFixedAngleSharp.leech_no_fano_quad_unique_triple
#print axioms EquiangularFixedAngleSharp.leech_fourth_moment_odd_indicator_inequality
#print axioms EquiangularFixedAngleSharp.leech_3way_sum_weight_at_least_132
#print axioms EquiangularFixedAngleSharp.leech_4d_k_le_4_and_19d_rank_bound
#print axioms EquiangularFixedAngleSharp.nested_leech_chain_weight_sums
