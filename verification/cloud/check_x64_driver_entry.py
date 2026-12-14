#!/usr/bin/env python3
"""Check the Rocq driver's input bytes and first call against the pinned ELF."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess

from inspect_x64_decline_image import inspect, require, sha

ROCQ = Path(__file__).resolve().parents[2] / "rocq"


def check(elf, assembly, include_mode=False):
    # The existing bounded extractor authenticates the complete files, the
    # executable PT_LOAD mapping and the absence of relocations in this slice.
    binary, asm = elf.read_bytes(), assembly.read_bytes()
    image, source, info = inspect(binary, asm)
    literal = (ROCQ / "X64DeclineBytes.v").read_text()
    body = re.search(r"Definition imageBytes : list Z := \[([\d;\s]+)\]\.", literal)
    require(body and bytes(int(x) for x in body[1].split(";")) == image,
            "Rocq literal differs from executable bytes")
    driver = (ROCQ / "X64DriverEntryBytes.v").read_text()
    symbols = subprocess.check_output(["readelf", "--wide", "--symbols", str(elf)], text=True)
    matches = [row.split() for row in symbols.splitlines() if row.endswith(" ca_start_a0")]
    require(len(matches) == 1 and matches[0][6].isdigit(), "expected a unique defined callee")
    callee = int(matches[0][1], 16)
    require(image[50] == 0xE8, "expected direct near call")
    delta, = struct.unpack_from("<i", image, 51)
    target = info["image_virtual_start"] + 55 + delta
    require(target == callee and f"Definition phaseA b := W (b + {callee})." in driver,
            "relative call disagrees with symbol or Rocq address")
    need, = struct.unpack_from("<Q", image, 2)
    allocation, = struct.unpack_from("<Q", image, 17)
    second, = struct.unpack_from("<Q", image, 42)
    require(allocation == second == need - 16 and
            f"Definition allocation : Z := {allocation}." in driver, "scratch geometry differs")
    lines = source.decode("ascii").splitlines()[:12]
    require(lines[-1] == "call ca_start_a0", "assembly call changed")
    result = {
        "scope": "ELF and source agreement for the driver entry. Loading and hardware remain open.",
        "full_port_complete": False,
        "elf_sha256": info["elf_sha256"], "assembly_sha256": info["assembly_sha256"],
        "literal_sha256": sha(image), "image_bytes": len(image),
        "ca_start": info["image_virtual_start"], "ca_start_a0": callee,
        "call_offset": 50, "displacement": delta, "successor_offset": 55,
        "region_size_threshold": need, "scratch_offset": allocation,
        "assembly": lines,
    }
    if include_mode:
        rows = [row.split() for row in symbols.splitlines() if row.endswith(" ca_setup")]
        require(len(rows) == 1 and rows[0][6].isdigit(), "expected one defined ca_setup")
        setup = int(rows[0][1], 16)
        mapping = info["load_mapping"]
        start = callee - mapping["virtual_address"]
        require(0 <= start and start + 38 <= mapping["file_size"], "mode code outside RX PT_LOAD")
        offset = mapping["file_offset"] + start
        code = binary[offset:offset + 38]
        mode = (ROCQ / "X64DriverModeBytes.v").read_text()
        body = re.search(r"Definition modeBytes : list Z := \[([\d;\s]+)\]\.", mode)
        require(body and bytes(int(x) for x in body[1].split(";")) == code, "wrong mode bytes")
        require(code[13:15] == b"\x0f\x82" and code[33] == 0xe9, "wrong mode branches")
        below, = struct.unpack_from("<i", code, 15)
        jump, = struct.unpack_from("<i", code, 34)
        require(callee + 19 + below == setup == callee + 38 + jump and
                f"Definition setupPC b := W (b + {setup})." in mode, "wrong mode target")
        require(struct.unpack_from("<Q", code, 2)[0] == allocation and
                struct.unpack_from("<i", code, 22)[0] == 3 and
                struct.unpack_from("<i", code, 29)[0] == 42976, "wrong mode guard or write")
        relocs = subprocess.check_output(["readelf", "-Wr", str(elf)], text=True)
        targets = [int(addr, 16) for addr in re.findall(r"^([0-9a-f]{16})\s+", relocs, re.M)]
        require(len(targets) == info["dynamic_relocations_inspected"] and
                all(t + 8 <= callee or t >= callee + 38 for t in targets), "unchecked mode relocation")
        lines = asm.decode("ascii").splitlines()
        idx = lines.index("ca_start_a0:")
        result["mode"] = {"file_offset": offset, "bytes": len(code), "sha256": sha(code),
                          "ca_setup": setup, "branch_displacements": [below, jump],
                          "dynamic_relocations_inspected": len(targets),
                          "assembly": lines[idx:idx+7]}
    require(binary == elf.read_bytes(), "ELF changed during inspection")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    parser.add_argument("--include-mode", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly, args.include_mode), indent=2))
