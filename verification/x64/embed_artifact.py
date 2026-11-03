#!/usr/bin/env python3
"""Embed every source line; Rocq's X64Parse, not Python, decodes instructions.

The generated parse certificates are proved by kernel computation and compose
using certifiedChunks_parse. This script's text embedding/file-I/O and the
assembler interpretation remain explicit external boundaries. It does not
generate a compiler-correctness certificate or assert the desired verdict.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

SOURCE_SHA256 = "87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf"
ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "con-agua-hol-light/artifact/checker.s"
HEADER = """From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Parse.
Import ListNotations X64Parse.
Open Scope string_scope.
"""


def literal(text: str) -> str:
    # Rocq string notation escapes a double quote by doubling it. No C escapes.
    return '"' + text.replace('"', '""') + '"'


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("--chunk-lines", type=int, default=500)
    ap.add_argument("--chunks-per-module", type=int, default=10)
    args = ap.parse_args()
    if min(args.chunk_lines, args.chunks_per_module) < 1:
        ap.error("chunk sizes must be positive")
    source = SOURCE.read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    if digest != SOURCE_SHA256:
        raise SystemExit(f"source identity mismatch: {digest}")
    text = source.decode("ascii")
    # split, rather than splitlines, preserves the trailing empty line and every
    # byte when rejoined by '\n'. The embedding has no line-ending conversion.
    lines = text.split("\n")
    assert "\n".join(lines).encode("ascii") == source
    args.output.mkdir(parents=True, exist_ok=True)
    modules: list[str] = []
    chunks: list[str] = []
    section = "Text"
    total = (len(lines) + args.chunk_lines - 1) // args.chunk_lines
    for group in range((total + args.chunks_per_module - 1) // args.chunks_per_module):
        module = f"X64Artifact{group:03d}"
        modules.append(module)
        output = [HEADER, f"(** Unmodified artifact SHA-256: {digest}. *)\n"]
        for j in range(args.chunks_per_module):
            number = group * args.chunks_per_module + j
            start = number * args.chunk_lines
            if start >= len(lines):
                break
            part = lines[start:start + args.chunk_lines]
            begin = section
            for line in part:
                if line == ".text":
                    section = "Text"
                elif line == ".section .rodata":
                    section = "Rodata"
                elif line == '.section .note.GNU-stack,"",@progbits':
                    section = "Note"
            chunk = f"chunk{number:04d}"
            chunks.append(chunk)
            output.extend([
                f"Definition {chunk}_source : list string := [\n",
                ";\n".join("  " + literal(line) for line in part),
                "].\n",
                f"Lemma {chunk}_valid : chunkValid {begin} {section} {chunk}_source = true.\n",
                "Proof. vm_compute; reflexivity. Qed.\n",
                f"Definition {chunk} : certifiedChunk :=\n",
                f"  @CertifiedChunk {begin} {section} {chunk}_source (decoded {begin} {chunk}_source)\n",
                f"    (@chunkValid_spec {begin} {section} {chunk}_source {chunk}_valid).\n",
            ])
        (args.output / f"{module}.v").write_text("".join(output))
    output = [HEADER, "From ConLeche Require Import " + " ".join(modules) + ".\n",
              "Definition checkerChunks : list certifiedChunk := [" + ";".join(chunks) + "].\n",
              "Definition checkerSource := joinsSource checkerChunks.\n",
              "Definition checkerFile := joinsFile checkerChunks.\n",
              f"Theorem checkerFile_parsed : parseLines Text checkerSource = Some ({section},checkerFile).\n",
              "Proof. apply certifiedChunks_parse. vm_compute; reflexivity. Qed.\n",
              "Print Assumptions checkerFile_parsed.\n"]
    (args.output / "X64Artifact.v").write_text("".join(output))
    # Select only a source position here. The following Rocq equations check
    # that the actual parsed source at that position equals the ABI blocks.
    # A wrong position, changed line or wrong block meaning fails in the kernel.
    abi_output = [HEADER, "From Stdlib Require Import ZArith.ZArith.\n",
                  "From ConLeche Require Import X64Proofs X64Layout X64Abi X64Artifact.\n",
                  "Import X64Words X64 X64Layout X64Abi.\n",
                  "Open Scope Z_scope.\n"]
    for label, block in [("ca_start", "startBlock"), ("ca_drv_decline", "declineBlock")]:
        line_index = lines.index(label + ":")
        chunk_number, offset = divmod(line_index, args.chunk_lines)
        prefix_lines = lines[chunk_number * args.chunk_lines:line_index]
        code_offset = sum(bool(line) and not line.startswith((".text", ".globl ")) for line in prefix_lines)
        chunk = f"chunk{chunk_number:04d}"
        module = f"X64Artifact{chunk_number // args.chunks_per_module:03d}"
        abi_output.extend([
            f"From ConLeche Require Import {module}.\n",
            f"Lemma checker_contains_{label} : Contains {block} (code checkerFile).\n",
            "Proof. unfold checkerFile.\n",
            f"  eapply chunk_contains with (c := {chunk}).\n",
            f"  - unfold checkerChunks. do {chunk_number} right. left; reflexivity.\n",
            f"  - unfold Contains. apply (@firstn_skipn_contains directive 4 {code_offset}).\n",
            "    vm_compute; reflexivity.\nQed.\n",
        ])
    abi_output.extend([
        "Theorem checker_driver_declines_small_region (h : Host (code checkerFile)) d ra :\n",
        "  U (regs d R9) < driverNeed -> load 8 (dmem d) (regs d RSP) = Some ra ->\n",
        "  Eventually (hostExecutable h) (DeclineResult d ra)\n",
        '    (State d (labels (hostExecutable h) "ca_start")).\n',
        "Proof. apply driver_declines_small_region; [apply checker_contains_ca_start|apply checker_contains_ca_drv_decline]. Qed.\n",
        "Print Assumptions checker_driver_declines_small_region.\n",
    ])
    (args.output / "X64ArtifactAbi.v").write_text("".join(abi_output))
    metadata = {"sha256": digest, "bytes": len(source), "source_lines": len(lines),
                "modules": modules + ["X64Artifact", "X64ArtifactAbi"], "chunks": len(chunks),
                "final_section": section}
    (args.output / "manifest.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(json.dumps({k: v for k, v in metadata.items() if k != "modules"}))


if __name__ == "__main__":
    main()
