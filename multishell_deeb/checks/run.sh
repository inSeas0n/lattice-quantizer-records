#!/bin/sh
# Checks the certificates of Theorem 2. From the result's folder:
#   python3 -m pip install -r checks/requirements.txt
#   sh checks/run.sh
# 1. check_pair.py: each certificate in pair/ proves an upper bound g for G(L), recounting the
#    short vectors of L with count_norms (compiled here with the C compiler CC, default cc).
# 2. check_local.py: each certificate in certs/ satisfies the other hypotheses of the Lean
#    theorem certificate_endpoint_int, with g and the minimal norm from its pair-bound certificate.
# 3. identify.py: the Gram matrices are those of the named lattices (the paper's Appendix D),
#    by the explicit isometries in identify.json.
# 4. Both programs reject every corrupted certificate that corrupt.py writes, and identify.py
#    rejects every corrupted copy of its data.
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
CC=${CC:-cc}
THREADS=${THREADS:-2}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$CC" -O2 -fopenmp -o "$T/count_norms" count_norms.c -lm 2>/dev/null ||
    "$CC" -O2 -o "$T/count_norms" count_norms.c -lm
for c in pair/*.json; do
    out=$("$PY" check_pair.py "$c" --counter "$T/count_norms" --threads "$THREADS") ||
        { echo "FAIL: $c: $out"; exit 1; }
    case $out in ACCEPT*) echo "ok: $out" ;; *) echo "FAIL: $c: $out"; exit 1 ;; esac
done
for c in certs/*.json; do
    out=$("$PY" check_local.py "$c") || { echo "FAIL: $c: $out"; exit 1; }
    case $out in ACCEPT*) echo "ok: $out" ;; *) echo "FAIL: $c: $out"; exit 1 ;; esac
done
out=$("$PY" identify.py identify.json) || { echo "FAIL: identify.py: $out"; exit 1; }
printf '%s\n' "$out"
"$PY" corrupt.py certs "$T/bad" > "$T/list.tsv"
tab=$(printf '\t')
count=0
while IFS="$tab" read -r kind file what; do
    status=0
    if [ "$kind" = pair ]; then
        out=$("$PY" check_pair.py "$T/bad/$file" --counter "$T/count_norms" --threads "$THREADS") || status=$?
    else
        out=$("$PY" check_local.py "$T/bad/$file") || status=$?
    fi
    case $out in REJECT*) ;; *) status=0 ;; esac
    [ "$status" -eq 1 ] || { echo "FAIL: corrupted certificate $file ($what) not rejected: $out"; exit 1; }
    count=$((count + 1))
done < "$T/list.tsv"
echo "ok: all $count corrupted certificates rejected"
out=$("$PY" identify.py identify.json --corrupt) || { echo "FAIL: identify.py --corrupt: $out"; exit 1; }
echo "$out"
