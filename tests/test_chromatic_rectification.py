"""Pytest suite and strict AST zero-float / zero-true-division audit for Cycle #67."""

from __future__ import annotations

import ast
from pathlib import Path

import sympy as sp

from scripts import verify_zero_float as vzf

REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFY_SCRIPT = REPO_ROOT / "scripts" / "verify_zero_float.py"


def test_ast_zero_float_and_zero_true_division() -> None:
    """Enforce zero float literals, zero float() calls, and zero '/' true-division
    operators in scripts/verify_zero_float.py."""
    source = VERIFY_SCRIPT.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(VERIFY_SCRIPT))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division '/' operator at line {node.lineno}")


def test_chromatic_pinching_identities() -> None:
    res = vzf.verify_chromatic_pinching_identities()
    assert res == {"c=2": True, "c=3": True, "c=4": True}


def test_dedekind_wh_colorings() -> None:
    counts = vzf.verify_dedekind_wh_colorings()
    assert counts == {2: 3, 3: 4, 4: 6, 5: 6, 6: 12, 7: 8, 8: 12, 9: 12}


def test_gell_mann_colorings() -> None:
    counts = vzf.verify_gell_mann_colorings()
    assert counts == {2: 3, 3: 7, 4: 7, 5: 11, 6: 11, 7: 15, 8: 15}


def test_exact_rational_N_minus_2_book_proof() -> None:
    ratios = vzf.verify_exact_rational_N_minus_2_book_proof()
    assert ratios == {4: 2, 5: 3, 6: 4}


def test_exact_2N_minus_2_W0_limit() -> None:
    limits = vzf.verify_exact_2N_minus_2_W0_limit()
    assert limits == {2: 2, 3: 4, 4: 6, 5: 8}


def test_n3_witness_and_full_commutator() -> None:
    res = vzf.verify_n3_witness_and_full_lindblad_gamma2()
    assert res["rq"] == 129258
    assert res["mu"] == 40000
    assert res["cert_ratio"] == sp.Rational(64629, 20000)
    assert res["cert_ratio"] > 3
    assert res["min_dd_margin"] == 128
    assert res["all_minors_pos"] is True


def test_n4_gell_mann_beats_wh4_ceiling() -> None:
    res = vzf.verify_n4_gell_mann_beats_wh4_ceiling()
    assert res["cert_ratio"] > 5
