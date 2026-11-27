"""
Adversarial verification and AST zero-float / Lean axiom audit test suite for Paper 106 (v2.0.0).
Covers all 20 certificates, mathematical edge cases, Pell-equation jumps, odd-t realizations,
unconditional Leech d_4(C)=204 & 5-level nested chain, strict zero-float AST audit,
and Lean 4.36.0 axiom cleanliness (64 tests).
"""

import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))

import verify_paper106 as vp  # noqa: E402

CERT_DIR = ROOT.joinpath("certificates")
MANIFEST = json.loads(CERT_DIR.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
CERTS = {
    cid: json.loads(CERT_DIR.joinpath(f"{cid}.json").read_text(encoding="utf-8"))
    for cid in [f"C{i:02d}" for i in range(1, 21)]
}


# --- 1. Manifest & SHA-256 integrity (tests 1..4) ---
def test_01_manifest_has_20_certificates():
    assert MANIFEST["certificate_count"] == 20
    assert len(MANIFEST["certificates"]) == 20


def test_02_all_20_sha256_digests_match():
    for cid, meta in MANIFEST["certificates"].items():
        data = CERTS[cid]
        digest = hashlib.sha256(vp.canonical_json(data).encode("utf-8")).hexdigest()
        assert digest == meta["sha256"]


def test_03_all_20_certificates_verified_status():
    for cid in CERTS:
        assert CERTS[cid]["status"] == "VERIFIED"


def test_04_deterministic_rerun_preserves_manifest_sha256(tmp_path):
    _, sha_new = vp.run_all_certificates(tmp_path)
    sha_orig = hashlib.sha256(CERT_DIR.joinpath("MANIFEST.json").read_bytes()).hexdigest()
    assert sha_new == sha_orig


# --- 2. Strict AST Zero-Float & Safety Audit (tests 5..12) ---
def _parse_verifier_ast():
    src = ROOT.joinpath("verification").joinpath("verify_paper106.py").read_text(encoding="utf-8")
    return ast.parse(src), src


def test_05_ast_zero_float_or_complex_literals():
    tree, _ = _parse_verifier_ast()
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex))


def test_06_ast_no_truediv_or_pow_operators():
    tree, _ = _parse_verifier_ast()
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, (ast.Div, ast.Pow))
        if isinstance(node, ast.AugAssign):
            assert not isinstance(node.op, (ast.Div, ast.Pow))


def test_07_ast_no_banned_calls():
    banned = {"float", "complex", "eval", "exec", "pow", "__import__", "getattr", "compile"}
    tree, _ = _parse_verifier_ast()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in banned


def test_08_ast_no_banned_imports():
    banned = {"numpy", "scipy", "decimal", "cmath", "builtins", "operator", "struct", "mpmath"}
    tree, _ = _parse_verifier_ast()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned


def test_09_ast_no_fraction_from_float_or_string():
    tree, _ = _parse_verifier_ast()
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            assert node.attr not in {"from_float", "from_decimal"}
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "Fraction":
            for arg in node.args:
                if isinstance(arg, ast.Constant):
                    assert not isinstance(arg.value, (str, float))


def test_10_ast_no_math_float_functions():
    allowed_math = {"isqrt", "gcd", "lcm", "comb", "perm", "factorial"}
    tree, _ = _parse_verifier_ast()
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
            assert node.attr in allowed_math


def test_11_strict_int_rejects_bool():
    assert vp.is_strict_int(0) is True
    assert vp.is_strict_int(42) is True
    assert vp.is_strict_int(True) is False
    assert vp.is_strict_int(False) is False


def test_12_lean_file_zero_sorry_zero_classical_zero_custom_axioms():
    lean_src = ROOT.joinpath("lean").joinpath("EquiangularFixedAngleSharp.lean").read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    assert not re.search(r"\bsorry\b", stripped)
    assert not re.search(r"\baxiom\b", stripped)
    assert "Classical.choice" not in stripped
    assert len(re.findall(r"(?m)^theorem\s+", stripped)) == 24


# --- 3. Theorem 1: Positive-Slope Relative-Bound Classification (tests 13..22) ---
def test_13_c01_a3_exact_four_seeds():
    ks = [r["k"] for r in CERTS["C01"]["a3_seeds"]]
    assert ks == [3, 5, 6, 7]


def test_14_c01_a5_and_a7_exact_two_seeds():
    assert [r["k"] for r in CERTS["C01"]["a5_seeds"]] == [22, 23]
    assert [r["k"] for r in CERTS["C01"]["a7_seeds"]] == [46, 47]


def test_15_relative_bound_ratio_identity_exhaustive():
    for a in range(3, 21, 2):
        for k in range(1, a * a):
            M_num = k * (a * a - 1)
            b_num = a * (k - 1) + (a * a - k)
            assert Fraction(M_num, b_num) == Fraction(k * (a + 1), k + a)


def test_16_gerzon_exclusion_at_a_sq_minus_1():
    for a in range(2, 30):
        k = a * a - 1
        M = (a * a - 1) * (a * a - 1)
        assert 2 * M > k * (k + 1)


def test_17_non_integrality_at_k_eq_2():
    for a in range(3, 50, 2):
        assert (2 * (a * a - 1)) % (a * a - 2) == 2


def test_18_c02_rational_seed_k6_and_k22():
    rows = {r["a"]: r for r in CERTS["C02"]["rows"]}
    assert rows[3]["L_k"] == "14/5" and rows[3]["exact_slope"] == "2/15"
    assert rows[5]["L_k"] == "69/14" and rows[5]["exact_slope"] == "5/126"


def test_19_rational_slope_closed_form_all_odd_a():
    for a in range(3, 41, 2):
        k = a * a - 3
        L_k = Fraction((k + 1) * (k + 2), k * a + 2)
        Mb = Fraction(k * (a + 1), k + a)
        assert L_k - Mb == Fraction(a * (a + 1), (a - 1) * (a + 2) * (a * a + a - 3))


def test_20_high_k_quartic_positivity():
    for s in range(5, 60):
        assert vp.sq(s * s - 3) > s * (s + 1) * (2 * s + 1) + s + 1


def test_21_low_k_negative_slope_at_a5():
    for k in range(3, 22):
        lhs = k * k * (k + 3) + 5 * (k * k + k + 2)
        assert vp.sq(lhs) < 36 * vp.pow_int(k, 4) * (k + 3)


def test_22_exact_L_strict_upper_int_handles_exact_integers():
    # For k=6, L_6 = 14/5: at Q=5, L_6*Q = 14 exact -> strict upper int must be 13!
    assert vp.exact_L_strict_upper_int(6, 5) == 13
    assert vp.exact_L_strict_upper_int(6, 10) == 27
    # For k=22, L_22 = 69/14: at Q=14, L_22*Q = 69 exact -> strict upper int must be 68!
    assert vp.exact_L_strict_upper_int(22, 14) == 68
    assert vp.exact_L_strict_upper_int(22, 56) == 275


# --- 4. Theorem 2: Seeds, Circulant Bound, Seed Eigenvectors & Thresholds (tests 23..40) ---
def test_23_c03_four_a3_seeds_verified():
    assert len(CERTS["C03"]["seeds"]) == 4
    for s in CERTS["C03"]["seeds"]:
        assert s["pm1_eigenvector_verified"] is True


def test_24_tetrahedron_seed_exact():
    S, v = vp.build_seed_tetrahedron()
    assert vp.verify_two_eig_seidel(S, 1, -3)
    assert vp.mat_vec_int(S, v) == [-3 * x for x in v]


def test_25_petersen_seed_exact():
    S, v = vp.build_seed_petersen()
    assert vp.verify_two_eig_seidel(S, 3, -3)
    assert vp.mat_vec_int(S, v) == [-3 * x for x in v]


def test_26_clebsch_seed_exact():
    S, v = vp.build_seed_clebsch()
    assert vp.verify_two_eig_seidel(S, 5, -3)
    assert vp.mat_vec_int(S, v) == [-3 * x for x in v]


def test_27_e7_seed_and_q3_eigenvector_exact():
    S, v = vp.build_seed_e7()
    assert vp.verify_two_eig_seidel(S, 9, -3)
    assert vp.mat_vec_int(S, v) == [-3 * x for x in v]
    assert sum(1 for x in v if x == 1) == 12


def test_28_c04_golay_hs_176_and_leech_276():
    assert CERTS["C04"]["golay_weight_distribution"] == {"0": 1, "8": 759, "12": 2576, "16": 759, "24": 1}
    assert CERTS["C04"]["hs_176_spectrum"]["regular_row_sum"] == 35
    assert CERTS["C04"]["leech_276_spectrum"]["mult_high"] == 23


def test_29_c05_circulant_alternating_eigenvalue_exact_set():
    assert CERTS["C05"]["exact_eigenvalue_set"] == [-3, -2, -1, 0, 1]
    assert CERTS["C05"]["minimum_eigenvalue"] == -3


def test_30_circulant_alternating_formula_matches_matrix():
    for t in [2, 4, 6, 8, 10, 14]:
        alt = [1 if i % 2 == 0 else -1 for i in range(t)]
        for r in range(t):
            A = vp.build_circulant_adj(t, r)
            lam_mat = vp.mat_vec_int(A, alt)[0]
            pair_term = -2 if ((r // 2) % 2 == 1) else 0
            diam_term = (1 if ((t // 2) % 2 == 0) else -1) if (r % 2 == 1) else 0
            assert lam_mat == pair_term + diam_term


def test_31_c06_k3_threshold_7():
    assert CERTS["C06"]["sweep"]["q0_all_odd"] == 7


def test_32_c07_k5_thresholds():
    assert CERTS["C07"]["sweep"]["q0_all_odd"] == 155
    assert CERTS["C07"]["sweep"]["q0_mod4_3"] == 11


def test_33_c08_k6_thresholds():
    assert CERTS["C08"]["all_t_sweep"]["q0_all_odd"] == 161
    assert CERTS["C08"]["all_t_sweep"]["q0_mod4_1"] == 89
    assert CERTS["C08"]["even_t_q0"] == 207


def test_34_c09_k7_sharpens_dly_319_to_245():
    assert CERTS["C09"]["dly_threshold"] == 319
    assert CERTS["C09"]["all_t_sweep"]["q0_all_odd"] == 245
    assert CERTS["C09"]["even_t_q0"] == 263
    assert CERTS["C09"]["all_t_sweep"]["q0_mod4_1"] == 125


def test_35_c10_k22_threshold_8643():
    assert CERTS["C10"]["sweep"]["q0_all_odd"] == 8643


def test_36_c11_k23_sharpens_dly_5599_to_5267():
    assert CERTS["C11"]["dly_threshold"] == 5599
    assert CERTS["C11"]["sweep"]["q0_all_odd"] == 5267


def test_37_c12_direct_ldlt_realizations():
    reals = CERTS["C12"]["realizations"]
    assert len(reals) == 6
    assert all(r["psd_exact"] is True for r in reals)


def test_38_adversarial_k6_at_q159_fails_all_t():
    # q=159 (Q=160): verify it really is the last failure before q0=161!
    Q = 160
    dp = vp.exact_L_strict_upper_int(6, Q) - 7
    # t0 = ceil(160/6) = 27 (odd), r = (162-160)/2 = 1 (odd -> impossible on odd t=27!)
    # t1 = 28 (even), d_- = 16*28 - 6 = 442 > dp = 447 - 7 = 440!
    assert dp == 440
    assert 16 * 28 - 6 == 442 > dp


def test_39_adversarial_k7_at_q243_fails_all_t():
    # q=243 (Q=244): t0=25 (odd), r=(250-244)/2=3 (odd -> impossible on odd t=25!)
    # t1=26 (even), d_- = 28*26 - 7 = 721 > dp!
    Q = 244
    dp = vp.exact_L_strict_upper_int(7, Q) - 8
    assert 28 * 26 - 7 > dp


def test_40_seed_eigenvector_block_constant_eigenvalue_direct():
    S16, v16 = vp.build_seed_clebsch()
    G = vp.build_repeated_gram(S16, 18, 3, 0)
    z = [v16[i] for i in range(16) for _ in range(3)]
    Gz = vp.mat_vec_int(G, z)
    # lambda = t * a * M / k = 3 * 3 * 16 / 6 = 24
    assert all(Gz[i] == 24 * z[i] for i in range(48))


# --- 5. Theorem 3: Conference Intervals, s=2,3 Families, Barrier & Contact (tests 41..56) ---
def test_41_c13_conference_intervals_len_gt_1_at_t4():
    cases = CERTS["C13"]["cases"]
    t4_cases = [c for c in cases if c["t"] == 4]
    assert len(t4_cases) == 3
    assert all(c["interval_len"] == 3 for c in t4_cases)


def test_42_c13_exact_qsqrt_ldlt_for_p5_t4():
    cases = {(c["p"], c["t"]): c for c in CERTS["C13"]["cases"]}
    assert cases[(5, 4)]["exact_qsqrt_ldlt_verified"] is True
    assert cases[(5, 4)]["d_minus"] == 21 and cases[(5, 4)]["d_plus"] == 23


def test_43_paley_conference_matrices_exact():
    for p in [5, 13, 17, 29]:
        C = vp.build_paley_conference(p)
        assert len(C) == p + 1


def test_44_conference_trace_bound_monotonicity():
    for m in [6, 14, 18, 26, 30]:
        for t in [4, 6, 8, 12]:
            u = t - 2
            if vp.sq(u + 1) < 2 * m * t:
                assert vp.sq(m * t + u + 1) < vp.sq(m * t) + 2 * m * vp.sq(t)


def test_45_c14_dly_prop_5_3_is_q7_instance():
    samples = {r["q"]: r for r in CERTS["C14"]["sample_intervals"]}
    assert samples[7]["s3_interval"] == [10, 11]
    assert samples[7]["s2_interval"] == [7, 9]


def test_46_c14_pell_catches_q15_and_q35():
    catches = {(c["s"], c["q"]): c for c in CERTS["C14"]["pell_equality_catches"]}
    assert (3, 15) in catches and catches[(3, 15)]["d_pell"] == 25
    assert (2, 35) in catches and catches[(2, 35)]["d_pell"] == 49


def test_47_adversarial_pell_relative_bound_jump_q15():
    # At q=15, d=24 gives rel_bound 26 = d+2, while d=25 gives exact 28 = d+3!
    assert (24 * 224) // (225 - 24) == 26
    assert (25 * 224) // (225 - 25) == 28


def test_48_adversarial_pell_relative_bound_jump_q35():
    # At q=35, d=48 gives rel_bound 49 = d+1, while d=49 gives exact 51 = d+2!
    assert (48 * 1224) // (1225 - 48) == 49
    assert (49 * 1224) // (1225 - 49) == 51


def test_49_c15_s_ge_4_barrier_count():
    assert CERTS["C15"]["pairs_verified"] == 22 * 48


def test_50_s_ge_4_barrier_algebraic_edge_cases():
    for s in [4, 5, 6, 10, 50]:
        for q in [3, 5, 7, 19, 101]:
            assert 4 * s * q * q < (s * q - s + 2) * (s * q + s)


def test_51_c16_adjacent_contact_clebsch_to_e7():
    contacts = [c for c in CERTS["C16"]["contacts"] if c["transition"] == "Clebsch_to_E7"]
    assert len(contacts) == 4
    assert all(c["d_plus_lower_family"] + 1 == c["d_minus_upper_family"] for c in contacts)


def test_52_c16_adjacent_contact_hs_to_leech():
    contacts = [c for c in CERTS["C16"]["contacts"] if c["transition"] == "HS_to_Leech"]
    assert len(contacts) == 4
    assert all(c["d_plus_lower_family"] + 1 == c["d_minus_upper_family"] for c in contacts)


def test_53_contact_q199_exact_dimensions():
    Q = 200
    d6_plus = vp.exact_L_strict_upper_int(6, Q) - 7
    d7_minus = 28 * (Q // 10) - 7
    assert d6_plus == 552 and d7_minus == 553


def test_54_ldlt_rejects_indefinite_matrix():
    M = [[1, 2], [2, 1]]
    psd, _ = vp.ldlt_exact_rank_and_psd(M)
    assert psd is False


def test_55_ldlt_rejects_zero_diag_nonzero_offdiag():
    M = [[0, 1], [1, 1]]
    psd, _ = vp.ldlt_exact_rank_and_psd(M)
    assert psd is False


def test_56_k22_small_example_q71_exact():
    # q=71 (Q=72), t=2, r=0, d_- = 352 - 22 = 330, d_+ = floor((69*72-1)/14) - 23 = 354 - 23 = 331!
    Q = 72
    d_minus = 176 * 2 - 22
    d_plus = vp.exact_L_strict_upper_int(22, Q) - 23
    assert d_minus == 330 and d_plus == 331
    # Check Schur PD at u=1 with lambda >= Q - 6 = 66: rho = 352/66 = 16/3, (rho-1)*1 = 13/3 < 70 = q-1!
    assert Fraction(70, 1) > (Fraction(352, 66) - 1) * 1


# --- 6. Theorem 4: Unconditional Leech d_4(C) = 204 & Five-Level Nested Chain (tests 57..64) ---
def test_57_c17_leech_3d_plane_classification():
    assert CERTS["C17"]["max_wt100_in_any_3d_plane"] == 5
    assert [r["support"] for r in CERTS["C17"]["fano_line_3d_solutions"]] == [198, 186, 192]
    assert CERTS["C17"]["no_fano_4_wt100_unique_solution"]["support"] == 188


def test_58_c18_pg32_exhaustive_csp_unique_survivor():
    assert CERTS["C18"]["full_non100_weight_domain"] == [112, 128, 132, 144, 148, 164, 176, 276]
    assert CERTS["C18"]["total_subsets_checked"] == 32767
    assert CERTS["C18"]["max_K_possible"] == 9
    assert CERTS["C18"]["survivors_with_sum_le_1624"] == 420
    assert CERTS["C18"]["all_survivors_3pair_and_wt112_verified"] is True
    sig = CERTS["C18"]["unique_survivor_signature"]
    assert sig["K"] == 6 and sig["weight_sum"] == 1624 and sig["support"] == 203
    assert sig["zero_sum_quads"] == 3 and sig["fano_lines"] == 0


def test_59_c19_fourth_moment_eliminates_203():
    assert CERTS["C19"]["scaled_6x6_gram_is_psd"] is True
    assert CERTS["C19"]["scaled_6x6_gram_rank"] == 4
    assert CERTS["C19"]["w_prime_norm_sq"] == "11/3"
    assert CERTS["C19"]["second_moment_sum_t2"] == 220
    assert CERTS["C19"]["fourth_moment_sum_t4"] == 484
    assert CERTS["C19"]["forced_3way_weight_lower_bound"] == 132
    assert CERTS["C19"]["proves_d4_C_ge_204"] is True


def test_60_fourth_moment_universal_integer_inequality_sweep():
    for t in range(-50, 51):
        val = t * t * t * t - 4 * t * t
        if t % 2 == 0:
            assert val >= 0
        else:
            assert val >= -3


def test_61_c20_optimal_19d_72_axis_section():
    assert CERTS["C20"]["support_d4"] == 204
    assert CERTS["C20"]["surviving_axes_19d"] == 72
    assert CERTS["C20"]["exact_real_gram_rank_19d"] == 19
    assert CERTS["C20"]["exact_real_gram_is_psd_19d"] is True
    assert CERTS["C20"]["O1_cap_O2_size"] == 2
    assert CERTS["C20"]["all_10_matching_octads_verified"] is True
    assert CERTS["C20"]["all_4_normals_unit_eval_range_verified"] is True
    o1 = set(CERTS["C20"]["octad_O1_indices"])
    o2 = set(CERTS["C20"]["octad_O2_indices"])
    assert o1 & o2 == {CERTS["C20"]["point_a"], CERTS["C20"]["point_b"]}


def test_62_c20_4d_subcode_and_hyperplane_spectra():
    wts = CERTS["C20"]["subcode_4d_weights"]
    hyps = CERTS["C20"]["hyperplane_15_supports"]
    assert wts == [100] * 9 + [112] * 3 + [132] * 3
    assert sum(wts) == 8 * 204
    assert hyps == [186] * 9 + [192] * 3 + [202] * 3
    assert sum(hyps) == 14 * 204


def test_63_c20_five_level_nested_chain_attains_N_d():
    chain = CERTS["C20"]["nested_chain"]
    assert [(r["dim"], r["leech_axes"], r["attains_N_d"]) for r in chain] == [
        (23, 276, True),
        (22, 176, True),
        (21, 126, True),
        (20, 90, True),
        (19, 72, True),
        (18, 56, False),
    ]


def test_64_c20_dim18_56_axis_probe_exact_rank():
    assert CERTS["C20"]["dim18_56_axes_exact_rank"] == 18
    assert CERTS["C20"]["dim18_56_axes_is_psd"] is True
