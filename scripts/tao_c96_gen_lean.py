#!/usr/bin/env python3
"""Deterministic Lean 4 data/check/theorem generator for the Tao-repo C96 study.

Emits `lean/Certs/TaoC96/{Data,CertChecks,Theorems}.lean` from the two exact-rational
order-6 flag-algebra certificates of [Xia2026b] (teorth/optimizationproblems C96):

  * cert_f6_monotone_ckls_0.3385.json.gz  (CKLS premise, c* = 677/2000,  beta = 1077/1250)
  * cert_f6_monotone_css_0.3387.json.gz   (pure CSS premise, c* = 3387/10000, beta = 1)

Source files are pinned by SHA-256 (verified before reading). Output is fully
deterministic (no timestamps, JSON iteration order preserved) so that
`scripts/tao_c96_replay.py` can re-run this generator and diff byte-for-byte.

Usage:
    python3 scripts/tao_c96_gen_lean.py <cert-ckls.json.gz> <cert-css.json.gz> <out-dir>
"""
import gzip
import hashlib
import json
import re
import sys
from pathlib import Path

# Pinned source hashes (README/SHA256SUMS.txt of xccElephant/caccetta-haggkvist-f6 @ f6cbb24).
PINNED = {
    "ckls": "35a64c128c5b86588e79cc19e5402bf845b8f9cc0513e2128da04273b5a90106",
    "css": "8aa4f9764e6f0233e728aff9900c9e261a944b6c189abc26fd9b959b8a55f5bc",
}

IDENT_OK = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_cert(tag: str, path: Path) -> dict:
    got = sha256(path)
    if got != PINNED[tag]:
        raise SystemExit(f"{tag}: SHA-256 mismatch for {path}\n  want {PINNED[tag]}\n  got  {got}")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.load(f)


def safe_name(tag: str, key: str) -> str:
    # Block keys live inside `namespace <tag>`, so the def name is the bare key.
    name = key if key else "f5lam"
    if not IDENT_OK.match(name):
        raise SystemExit(f"unsafe Lean identifier for block key {key!r}")
    return name


def chunk_list(xs, n):
    return [xs[i : i + n] for i in range(0, len(xs), n)]


def emit_int_list(lines, name, xs, per_chunk=200):
    """Emit `def name : List Int` chunked for fast elaboration, then concatenate."""
    chunks = chunk_list(xs, per_chunk)
    if not chunks:
        lines.append(f"def {name} : List Int := []")
        return
    for ci, ch in enumerate(chunks):
        if len(chunks) == 1:
            lines.append(f"def {name} : List Int := [{', '.join(map(str, ch))}]")
            return
        lines.append(f"def {name}_c{ci} : List Int := [{', '.join(map(str, ch))}]")
    lines.append(f"def {name} : List Int := " + " ++ ".join(f"{name}_c{ci}" for ci in range(len(chunks))))


def emit_pair_list(lines, name, pairs, per_chunk=250):
    chunks = chunk_list(pairs, per_chunk)
    if not chunks:
        lines.append(f"def {name} : List (Int × Int) := []")
        return
    for ci, ch in enumerate(chunks):
        if len(chunks) == 1:
            lines.append(
                f"def {name} : List (Int × Int) := [{', '.join(f'({a}, {b})' for a, b in ch)}]"
            )
            return
        lines.append(
            f"def {name}_c{ci} : List (Int × Int) := "
            f"[{', '.join(f'({a}, {b})' for a, b in ch)}]"
        )
    lines.append(f"def {name} : List (Int × Int) := " + " ++ ".join(f"{name}_c{ci}" for ci in range(len(chunks))))


def emit_quad_list(lines, name, quads, per_chunk=250):
    chunks = chunk_list(quads, per_chunk)
    if not chunks:
        lines.append(f"def {name} : List (Int × Int × Int × Int) := []")
        return
    for ci, ch in enumerate(chunks):
        if len(chunks) == 1:
            lines.append(
                f"def {name} : List (Int × Int × Int × Int) := "
                f"[{', '.join(f'({a}, {b}, {c}, {d})' for a, b, c, d in ch)}]"
            )
            return
        lines.append(
            f"def {name}_c{ci} : List (Int × Int × Int × Int) := "
            f"[{', '.join(f'({a}, {b}, {c}, {d})' for a, b, c, d in ch)}]"
        )
    lines.append(f"def {name} : List (Int × Int × Int × Int) := " + " ++ ".join(f"{name}_c{ci}" for ci in range(len(chunks))))


def emit_block(lines, full_name, rows, comment):
    """Emit one lower-triangular integer Cholesky factor, one def per row."""
    lines.append(f"/-- {comment} -/".replace("\n", " "))
    for i, row in enumerate(rows):
        lines.append(f"def {full_name}_row{i} : List Int := [{', '.join(map(str, row))}]")
    lines.append(f"def {full_name} : List (List Int) := [{', '.join(f'{full_name}_row{i}' for i in range(len(rows)))}]")


def gen_cert(tag: str, cert: dict, out: Path):
    lines: list[str] = []
    c_num, c_den = cert["c"]
    b_num, b_den = cert["beta"]
    DL, D = cert["D_L"], cert["D"]

    lines.append(f"namespace {tag}")
    lines.append("")
    lines.append("-- Metadata")
    lines.append(f"def cNum : Int := {c_num}")
    lines.append(f"def cDen : Int := {c_den}")
    lines.append(f"def bNum : Int := {b_num}")
    lines.append(f"def bDen : Int := {b_den}")
    lines.append(f"def DL : Int := {DL}")
    lines.append(f"def D : Int := {D}")
    lines.append("")

    block_theorems = []  # (lean_name, json_kind, key, dim)
    lines.append("-- L_f6_sos: exact integer Cholesky factors (F6 SOS blocks)")
    for key, rows in cert["L_f6_sos"].items():
        name = safe_name(tag, key)
        m = len(rows)
        assert all(len(r) == i + 1 for i, r in enumerate(rows)), f"bad triangle {key}"
        assert all(isinstance(x, int) for r in rows for x in r), f"non-int {key}"
        emit_block(lines, name, rows, f"{tag} L_f6_sos block `{key}`, {m}x{m} integer Cholesky factor (row {m-1} is the last).")
        block_theorems.append((name, "L_f6_sos", key, m))
    lines.append("")

    lines.append("-- L_f5_lam: F5 lambda SOS block")
    name = safe_name(tag, "f5lam")
    rows = cert["L_f5_lam"]
    m = len(rows)
    assert all(len(r) == i + 1 for i, r in enumerate(rows)), "bad triangle f5lam"
    emit_block(lines, name, rows, f"{tag} L_f5_lam block, {m}x{m} integer Cholesky factor.")
    block_theorems.append((name, "L_f5_lam", "", m))
    lines.append("")

    lines.append("-- L_f6_wsos: Volec-type weighted SOS blocks")
    for key, rows in cert["L_f6_wsos"].items():
        name = safe_name(tag, key)
        m = len(rows)
        assert all(len(r) == i + 1 for i, r in enumerate(rows)), f"bad triangle {key}"
        emit_block(lines, name, rows, f"{tag} L_f6_wsos block `{key}`, {m}x{m} integer Cholesky factor.")
        block_theorems.append((name, "L_f6_wsos", key, m))
    lines.append("")

    lines.append("-- out_reg_b: out-regularity identity coefficients (length = |F5_lam| basis)")
    b = cert["out_reg_b"]
    assert len(b) == 1429, "out_reg_b length"
    emit_int_list(lines, "outRegB", b)
    lines.append("")

    lines.append("-- lin_f6_nz / lin_f5_nz: nonnegative sparse coefficients of the linear")
    lines.append("-- induction inequalities (F5 description strings are checked on the Python side;")
    lines.append("-- only the integer payload enters the kernel-checked data).")
    l6 = [(int(i), int(v)) for i, v in cert["lin_f6_nz"]]
    l5 = [(int(i), int(v)) for i, _desc, v in cert["lin_f5_nz"]]
    emit_pair_list(lines, "linF6", l6)
    emit_pair_list(lines, "linF5", l5)
    lines.append("")

    lines.append("-- ckls_g2 / ckls_g3: CKLS feedback-arc-set AM-GM cone payloads (idx, p, w, mu)")
    g2 = [(int(a), int(b_), int(c), int(d)) for a, b_, c, d in cert["ckls_g2"]]
    g3 = [(int(a), int(b_), int(c), int(d)) for a, b_, c, d in cert["ckls_g3"]]
    emit_quad_list(lines, "cklsG2", g2)
    emit_quad_list(lines, "cklsG3", g3)
    lines.append("")
    lines.append(f"end {tag}")
    lines.append("")

    out.write_text("\n".join(lines), encoding="utf-8")
    return {
        "tag": tag,
        "c": [c_num, c_den],
        "beta": [b_num, b_den],
        "DL": DL,
        "D": D,
        "blocks": block_theorems,
        "outRegB_len": len(b),
        "linF6_len": len(l6),
        "linF5_len": len(l5),
        "g2_len": len(g2),
        "g3_len": len(g3),
    }


def gen_checks(meta: dict, out: Path):
    tag = meta["tag"]
    lines = [
        "import Certs.TaoC96.Check",
        "import Certs.TaoC96.Data",
        "",
        "/-!",
        f"# Pure-Kernel Certificate Data Checks for the {tag} C96 certificate (`Certs.TaoC96.CertChecks`)",
        "",
        "Every check below is a closed `decide +kernel` theorem over the generated exact-integer data in",
        "`Certs.TaoC96.Data`: triangular shape, positive Cholesky diagonal, AM-GM cone validity",
        "(4*p*w >= mu^2 with p,w,mu >= 0), nonnegativity of the linear induction coefficients, and the",
        "certificate metadata (c* > 1/3, beta > 0, D = DL^2 > 0). Generated by",
        "`scripts/tao_c96_gen_lean.py`; see `logs/study_tao_c96.md` for the provenance chain.",
        "-/",
        "",
        "namespace Certs.TaoC96",
        "",
        "set_option maxRecDepth 400000",
        "set_option maxHeartbeats 4000000",
        "",
    ]
    nblocks = 0
    for name, _kind, _key, _m in meta["blocks"]:
        lines.append(f"theorem {tag}_{name}_shapeOK : rowLenOK {tag}.{name} = true := by decide +kernel")
        lines.append(f"theorem {tag}_{name}_diagOK : diagPosOK {tag}.{name} = true := by decide +kernel")
        nblocks += 1
    lines.append("")
    lines.append(f"theorem {tag}_g2_conesOK : coneOK {tag}.cklsG2 = true := by decide +kernel")
    lines.append(f"theorem {tag}_g3_conesOK : coneOK {tag}.cklsG3 = true := by decide +kernel")
    lines.append(f"theorem {tag}_lin6_nonneg : linNonnegOK {tag}.linF6 = true := by decide +kernel")
    lines.append(f"theorem {tag}_lin5_nonneg : linNonnegOK {tag}.linF5 = true := by decide +kernel")
    lines.append(
        f"theorem {tag}_outRegB_len : {tag}.outRegB.length = {meta['outRegB_len']} := by decide +kernel"
    )
    lines.append(
        f"theorem {tag}_lin6_len : {tag}.linF6.length = {meta['linF6_len']} := by decide +kernel"
    )
    lines.append(
        f"theorem {tag}_lin5_len : {tag}.linF5.length = {meta['linF5_len']} := by decide +kernel"
    )
    lines.append(
        f"theorem {tag}_g2_len : {tag}.cklsG2.length = {meta['g2_len']} := by decide +kernel"
    )
    lines.append(
        f"theorem {tag}_g3_len : {tag}.cklsG3.length = {meta['g3_len']} := by decide +kernel"
    )
    lines.append(
        f"theorem {tag}_metaOK : metaOK {tag}.cNum {tag}.cDen {tag}.bNum {tag}.bDen {tag}.DL {tag}.D = true := by decide +kernel"
    )
    lines.append("")
    lines.append("end Certs.TaoC96")
    lines.append("")
    out.write_text("\n".join(lines), encoding="utf-8")
    return nblocks


def gen_theorems(meta: dict, out: Path):
    tag = meta["tag"]
    lines = [
        "import Certs.TaoC96.CertChecks",
        "import Certs.TaoC96.Cholesky",
        "",
        "/-!",
        f"# Positive-Semidefiniteness Theorems for the {tag} C96 certificate blocks (`Certs.TaoC96.Theorems`)",
        "",
        "Each of the 43 exact-integer Cholesky blocks of the certificate has positive-semidefinite scaled",
        "Gram quadratic form `D^-1 * L * L^T` (the property the sum-of-squares certificate needs), by the",
        "reusable Gram positive-semidefiniteness lemma `posSemidef_scaledGram` in `Cholesky.lean`; the scale",
        "`D > 0` is discharged by a pure-kernel `decide +kernel` over the generated exact data.",
        "-/",
        "",
        "namespace Certs.TaoC96",
        "",
        "set_option maxRecDepth 400000",
        "set_option maxHeartbeats 4000000",
        "",
    ]
    for name, _kind, _key, _m in meta["blocks"]:
        lines.append(
            f"theorem {tag}_{name}_posSemidef : (scaledGram {tag}.{name} {tag}.D).PosSemidef :="
        )
        lines.append(
            f"  posSemidef_scaledGram {tag}.{name} {tag}.D (by decide +kernel)"
        )
        lines.append("")
    lines.append("end Certs.TaoC96")
    lines.append("")
    out.write_text("\n".join(lines), encoding="utf-8")


def main():
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    ckls_path, css_path, out_dir = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    out_dir.mkdir(parents=True, exist_ok=True)

    cert_ckls = load_cert("ckls", ckls_path)
    cert_css = load_cert("css", css_path)

    # Data.lean: header + both namespaces.
    header = [
        "/-!",
        "# Generated Exact-Integer Certificate Data for Tao C96 (`Certs.TaoC96.Data`)",
        "",
        "GENERATED FILE - do not edit by hand. Regenerate with:",
        "    python3 scripts/tao_c96_gen_lean.py <ckls.json.gz> <css.json.gz> <out>",
        "",
        "Source certificates (teorth/optimizationproblems C96, [Xia2026b] @ commit",
        "f6cbb245adda7101940937bdcf5422ffec372cb7, SHA-256 pinned in the generator):",
        f"  * ckls: cert_f6_monotone_ckls_0.3385.json.gz  sha256 {PINNED['ckls']}",
        f"  * css:  cert_f6_monotone_css_0.3387.json.gz   sha256 {PINNED['css']}",
        "",
        "All entries are the exact integer payloads of the JSON certificates; `Q = L * L^T` is deliberately",
        "NOT embedded (positive definiteness is proved from the triangular factor alone in `Cholesky.lean`,",
        "and `scripts/tao_c96_replay.py` recomputes Q exactly on the Python side).",
        "-/",
        "namespace Certs.TaoC96",
        "",
    ]
    body: list[str] = []
    meta_ckls = gen_cert("ckls", cert_ckls, out_dir / "_ckls_body.lean")
    meta_css = gen_cert("css", cert_css, out_dir / "_css_body.lean")
    body += (out_dir / "_ckls_body.lean").read_text().splitlines()
    body += [""]
    body += (out_dir / "_css_body.lean").read_text().splitlines()
    (out_dir / "Data.lean").write_text("\n".join(header + body + ["", "end Certs.TaoC96", ""]) , encoding="utf-8")
    (out_dir / "_ckls_body.lean").unlink()
    (out_dir / "_css_body.lean").unlink()

    n1 = gen_checks(meta_ckls, out_dir / "CertChecks_ckls.lean.tmp")
    n2 = gen_checks(meta_css, out_dir / "CertChecks_css.lean.tmp")
    # Merge the two check files under one namespace umbrella.
    ckls_txt = (out_dir / "CertChecks_ckls.lean.tmp").read_text()
    css_txt = (out_dir / "CertChecks_css.lean.tmp").read_text()
    (out_dir / "CertChecks_ckls.lean.tmp").unlink()
    (out_dir / "CertChecks_css.lean.tmp").unlink()
    head = ckls_txt.split("namespace Certs.TaoC96", 1)[0]
    ckls_body = ckls_txt.split("namespace Certs.TaoC96", 1)[1].rsplit("end Certs.TaoC96", 1)[0]
    css_body = css_txt.split("namespace Certs.TaoC96", 1)[1].rsplit("end Certs.TaoC96", 1)[0]
    (out_dir / "CertChecks.lean").write_text(
        head + "namespace Certs.TaoC96\n" + ckls_body + "\n" + css_body + "end Certs.TaoC96\n",
        encoding="utf-8",
    )

    th1 = out_dir / "Theorems_ckls.lean.tmp"
    th2 = out_dir / "Theorems_css.lean.tmp"
    gen_theorems(meta_ckls, th1)
    gen_theorems(meta_css, th2)
    t1 = th1.read_text()
    t2 = th2.read_text()
    th1.unlink()
    th2.unlink()
    head = t1.split("namespace Certs.TaoC96", 1)[0]
    b1 = t1.split("namespace Certs.TaoC96", 1)[1].rsplit("end Certs.TaoC96", 1)[0]
    b2 = t2.split("namespace Certs.TaoC96", 1)[1].rsplit("end Certs.TaoC96", 1)[0]
    (out_dir / "Theorems.lean").write_text(
        head + "namespace Certs.TaoC96\n" + b1 + "\n" + b2 + "end Certs.TaoC96\n", encoding="utf-8"
    )

    manifest = {
        "generated_by": "scripts/tao_c96_gen_lean.py",
        "source_repo": "https://github.com/xccElephant/caccetta-haggkvist-f6 @ f6cbb245adda7101940937bdcf5422ffec372cb7",
        "sources": {"ckls": sha256(ckls_path), "css": sha256(css_path)},
        "ckls": {k: v for k, v in meta_ckls.items() if k != "blocks"} | {"n_blocks": len(meta_ckls["blocks"])},
        "css": {k: v for k, v in meta_css.items() if k != "blocks"} | {"n_blocks": len(meta_css["blocks"])},
        "sha256_outputs": {
            f: hashlib.sha256((out_dir / f).read_bytes()).hexdigest()
            for f in ["Data.lean", "CertChecks.lean", "Theorems.lean"]
        },
    }
    (out_dir / "tao_c96_manifest.json").write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8")
    print(f"generated Data/CertChecks/Theorems + manifest in {out_dir}")
    print(f"  ckls: {len(meta_ckls['blocks'])} blocks, lin6={meta_ckls['linF6_len']}, lin5={meta_ckls['linF5_len']}, g2={meta_ckls['g2_len']}, g3={meta_ckls['g3_len']}")
    print(f"  css:  {len(meta_css['blocks'])} blocks")


if __name__ == "__main__":
    main()