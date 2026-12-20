#!/usr/bin/env bash
set -euo pipefail
lean --version
lean T0pi_dyn.lean
lean -o T0pi_convproc.olean T0pi_convproc.lean
LEAN_PATH=. lean T0pi_chud.lean
TMP=$(mktemp -d)
cd "$TMP" && python3 "$OLDPWD/scripts/dyn_run.py" > /dev/null
python3 - "$TMP/dyn_report.json" "$OLDPWD/data/dyn_report.json" <<'PYEOF'
import json, sys
a = json.load(open(sys.argv[1])); b = json.load(open(sys.argv[2]))
a.pop('elapsed_sec', None); b.pop('elapsed_sec', None)
sys.exit(0 if a == b else 1)
PYEOF
echo "VERIFY OK: theorems compile, brute-force replay matches archive."
