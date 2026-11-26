"""
Build Verify196_standalone.lean: an independent check of the Kohlmeyer-Kruer Lean proof
of Erdos problem #196 against the official Formal Conjectures statement.

Their repository (github.com/lkruer/conjectures) has no license file, so their proof is
not copied here. This script downloads it, checks its SHA-256 against the value in their
own SHA256SUMS, and puts its first 629 lines (everything except their `target` wrapper,
which needs a private macro) between header.lean and footer.lean.

Usage:  python assemble.py  [output path, default Verify196_standalone.lean]
"""
import hashlib, sys, urllib.request
from pathlib import Path

URL = ("https://raw.githubusercontent.com/lkruer/conjectures/8ede860/"
       "problems/erdos-196/lean/Erdos196.lean")
SHA256 = "e65c98a926ce4eca5df30277790c8b3dbcc630074ceaa24a551464951b3d2826"
BODY_LINES = 629

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "Verify196_standalone.lean"

data = urllib.request.urlopen(URL, timeout=60).read()
digest = hashlib.sha256(data).hexdigest()
if digest != SHA256:
    sys.exit(f"SHA-256 mismatch: got {digest}, expected {SHA256}")

body = b"".join(data.splitlines(keepends=True)[:BODY_LINES])
header = (here / "header.lean").read_bytes()
footer = (here / "footer.lean").read_bytes()
out.write_bytes(header + body + footer)
print(f"wrote {out} ({BODY_LINES} proof lines, source sha256 ok)")
