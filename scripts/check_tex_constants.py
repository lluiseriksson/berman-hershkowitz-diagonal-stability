#!/usr/bin/env python3
"""Cross-check every numerical constant, author branding rule, and prose style
invariant between paper/main.tex, README.md, and verify/verify_zero_float.py."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from verify import verify_zero_float as zf


def main() -> None:
    tex_path = ROOT / "paper" / "main.tex"
    readme_path = ROOT / "README.md"
    license_path = ROOT / "LICENSE"
    lean_path = ROOT / "lean" / "BermanHershkowitz.lean"

    tex = tex_path.read_text(encoding="utf-8")
    readme = readme_path.read_text(encoding="utf-8")
    lic = license_path.read_text(encoding="utf-8")
    lean = lean_path.read_text(encoding="utf-8")

    # 1. Canonical author branding: strictly "Lluis Eriksson", zero tilde variants.
    for label, text in [("paper/main.tex", tex), ("README.md", readme), ("LICENSE", lic)]:
        assert "Lluis Eriksson" in text, f"{label}: missing canonical author 'Lluis Eriksson'"
        for banned in ["Lluís", "Llu\\'i", "Llu\\'\\i", "Llu{\\'i}", "Llu{\\'\\i}"]:
            assert banned not in text, f"{label}: banned accented author variant '{banned}'"

    # 2. Zero dashes (--, em-dash, en-dash) in public prose.
    for label, text in [("paper/main.tex", tex), ("README.md", readme)]:
        for bad_dash in ["--", "\u2014", "\u2013"]:
            assert bad_dash not in text, f"{label}: forbidden dash {bad_dash!r} found"

    # 3. Zero placeholders or sorry/admit/native_decide.
    for label, text in [("paper/main.tex", tex), ("README.md", readme), ("lean", lean)]:
        for tok in ["TODO", "FIXME", "TBD"]:
            assert tok not in text, f"{label}: placeholder {tok!r} found"
    for tok in ["sorry", "admit", "native_decide"]:
        assert tok not in lean, f"lean/BermanHershkowitz.lean: forbidden token {tok!r}"

    # 4. Run zero-float verifier and cross-check every reported constant in paper/main.tex.
    res = zf.verify_all()
    assert res["ast"] == (0, 0, 0)

    required_tokens = [
        # Theorem 1 primal certificates (A_3, A_4, A_5)
        "(6, 23, 56)",
        "(8, 23, 80)",
        "(100, 724, 6106)",
        "\\diag(1, 2, 4)",
        "\\diag(1, 3, 8)",
        "\\diag(10, 31, 99)",
        # Theorem 1 dual certificates (A_6, A_{>=7}, A_9)
        "-414", "500", "-169", "126", "75", "-88",
        "-2790", "-600", "-2158",
        "-21", "29", "-12", "10", "4", "-6",
        "192 - 28m", "569 - 84m", "-12",
        "-11", "15", "-6", "5", "2", "-3",
        "(-30, -43, -6)",
        "19/100", "21/2000", "-3789/250",
        # Theorem 2 phase transition and A_0(6/7)
        "0.8284271247461901",
        "-41", "50", "-17", "15", "9", "-11",
        "-\\frac{66}{7}", "-\\frac{88}{7}",
        # Theorem 3 B_n
        "3n - 1", "1/49", "\\frac{701}{700}", "\\frac{101}{100}",
        # Theorem 4(a) Toeplitz
        "-5904", "4200", "-833", "2160", "756", "-539",
        "-1306368", "-465696", "-211288",
        "66440448", "45281460", "8644286",
        "-\\frac{666988992}{625}", "-\\frac{37835343}{125}", "-\\frac{1126053565}{6250}",
        # Theorem 4(b) Cauchy
        "111", "-10000", "9679", "-70", "734", "759",
        "-\\frac{63145}{231}", "-\\frac{927560}{759}", "-\\frac{174667}{138}",
        # Theorem 4(c) Vandermonde
        "-3851100", "50000", "-115", "-356400", "-900", "82",
        "-18997278300", "-391240000", "-2620175",
        # Theorem 5(c) lambda_univ
        "4.8105828063137565",
        "(4.81058, 4.81059)",
        "2193304/10^6", "2193305/10^6", "2236/1000", "0.976", "0.024",
    ]
    missing = [tok for tok in required_tokens if tok not in tex]
    assert not missing, f"paper/main.tex missing expected verified constants: {missing}"

    # Verify exact numerical agreement with returned values from verify_zero_float.py
    assert [int(x) for x in res["diag_A6_H6"]] == [-2790, -600, -2158]
    assert [int(x) for x in res["diag_A9_H9"]] == [-30, -43, -6]
    assert str(res["det_had_A9_S"]) == "-3789/250"
    assert [str(x) for x in res["diag_C3_H"]] == ["-63145/231", "-927560/759", "-174667/138"]
    assert [int(x) for x in res["diag_V3_H"]] == [-18997278300, -391240000, -2620175]

    print(f"CHECK_TEX_CONSTANTS_PASS ({len(required_tokens)} constants + branding + style verified)")


if __name__ == "__main__":
    main()
